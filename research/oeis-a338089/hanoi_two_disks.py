"""Allow changes to any two disks, including disks separated by fixed disks."""
from collections import deque
from functools import lru_cache
import json
from pathlib import Path

import numpy as np

from HanoiPaths import moves
from hanoi_certificate import inspect
from hanoi_middle import Block, INF, product, translate
from hanoi_opportunities import advance, available
from hanoi_shortcuts import compile_rules


@lru_cache(None)
def closure(edges,big_blocked):
    dist=np.full((16,16),INF,dtype=np.int32)
    for s in range(16):
        dist[s,s]=0
        queue=deque([s])
        while queue:
            x=queue.popleft()
            for y,d,p in moves(x,2):
                if not (edges>>p&1) or (d==1 and not (available(big_blocked)>>p&1)):
                    continue
                if dist[s,y]==INF:
                    dist[s,y]=dist[s,x]+1
                    queue.append(y)
    return dist


def literal_base(signatures):
    @lru_cache(None)
    def during(word,mask):
        out=closure(0,mask)
        for alphabet in word:
            out=product(out,closure(alphabet,mask))
        return out
    return np.array([[during(w,mask) for w in signatures[0]] for mask in range(16)])


def insert(table,prog,block):
    # Erase the moves of the newly free disk and subtract their original number.
    @lru_cache(None)
    def part(mask,j,s,k):
        return block.orient(table[block.maskmaps[mask,s,k]],j,s,k)
    out=np.empty_like(table)
    for mask in range(len(table)):
        for i,(_,children) in enumerate(prog):
            z=part(mask,*children[0])
            for child in children[1:]:
                z=product(z,part(mask,*child))
            out[mask,i]=translate(z,1-len(children))
    return out


def fixed(table,prog,block,middle):
    @lru_cache(None)
    def part(mask,j,s,k):
        return block.orient(table[block.maskmaps[mask,s,k]],j,s,k)
    gates = [[x for x in range(16) if (x%4 not in (e,(e+1)%4))] for e in range(4)] if middle else block.gates
    out=np.empty_like(table)
    for mask in range(len(table)):
        for i,(p,cs) in enumerate(prog):
            z=part(mask | (1<<p) if middle else 0,*cs[0])
            for j,c in enumerate(cs[1:]):
                e=(p+j)%4
                nxt=part(mask | (1<<((e+1)%4)) if middle else 0,*c)
                g=gates[e]
                z=product(z[:,g],nxt[g,:])
            out[mask,i]=z
    return out


def check():
    rows=json.loads(Path(__file__).with_name('hanoi_rules.json').read_text())
    prog=compile_rules(rows)
    top=inspect(rows)[2]
    block=Block(2)
    sig=[[((available(m),) if available(m) else ())]*45 for m in range(16)]
    for b in range(5):
        t=insert(literal_base(sig),prog,block)
        mids=[]
        latest=0
        for m in range(36):
            if len(mids)==2 and np.array_equal(mids[0],t):
                print('smaller',b,'middle cycle',m-2,m,'latest larger repetition',latest,flush=True)
                break
            u=insert(t[:1],prog,block)
            outs=[]
            for h in range(36):
                delta=int(u[0,top,0,-1])
                if delta:
                    print('difference',b,m,h,delta,flush=True)
                    return
                if len(outs)==2 and np.array_equal(outs[0],u):
                    latest=max(latest,h)
                    break
                outs=(outs+[u])[-2:]
                u=fixed(u,prog,block,False)
            else:
                raise ValueError(('larger',b,m))
            mids=(mids+[t])[-2:]
            t=fixed(t,prog,block,True)
        else:
            raise ValueError(('middle',b))
        nxt=advance(sig,prog)
        if b==4:
            assert sig==nxt
        sig=nxt


if __name__=='__main__':
    check()
