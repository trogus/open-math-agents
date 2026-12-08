"""Check arbitrary placement of a free block within the disk order."""
from collections import deque
from functools import lru_cache
import json
from pathlib import Path
import sys

import numpy as np

from HanoiPaths import moves
from hanoi_certificate import inspect
from hanoi_shortcuts import compile_rules, encode


INF = 2**28


def product(a,b):
    # Unreachable entries stay unreachable, also when finite entries are negative.
    assert np.all((a==INF) | (np.abs(a)<INF//4))
    assert np.all((b==INF) | (np.abs(b)<INF//4))
    out=np.full((len(a),b.shape[1]),INF,dtype=np.int32)
    for i in range(a.shape[1]):
        x,y=a[:,[i]],b[[i],:]
        np.minimum(out,np.where((x==INF)|(y==INF),INF,x+y),out=out)
    return out


def translate(mat, amount):
    assert abs(amount)<INF//4 and np.all((mat==INF) | (np.abs(mat)<INF//4))
    return np.where(mat==INF, INF, mat+amount)


class Block:
    def __init__(self,width):
        self.width=width
        states=range(4**width)
        points=[tuple((s>>(2*i)) & 3 for i in range(width)) for s in states]
        self.gates=[np.array([i for i,t in enumerate(points)
                              if all(p not in (e,(e+1)%4) for p in t)])
                    for e in range(4)]
        self.maps={(s,k):[encode((s*p+k)%4 for p in t) for t in points]
                   for s in (1,-1) for k in range(4)}
        self.maskmaps={(mask,s,k):sum(1<<((s*p+k)%4) for p in range(4) if mask>>p&1)
                       for mask in range(16) for s,k in self.maps}
        adjacency=[[(y,(1<<p)|(1<<((p+1)%4))) for y,_,p in moves(x,width)] for x in states]
        self.static=[]
        for mask in range(16):
            dist=np.full((len(states),len(states)),INF,dtype=np.int32)
            for start in states:
                row=dist[start]
                row[start]=0
                queue=deque([start])
                while queue:
                    x=queue.popleft()
                    for y,edge in adjacency[x]:
                        if not edge & mask and row[y]==INF:
                            row[y]=row[x]+1
                            queue.append(y)
            self.static.append(dist)

    def orient(self,table,j,sign,k):
        mat=table[j]
        idx=self.maps[sign,k]
        return (mat if sign==1 else mat.T)[np.ix_(idx,idx)]


def small_step(table,prog,block):
    # The largest of the fixed small disks stays on one peg in each child.
    @lru_cache(None)
    def part(mask,j,s,k):
        mask=block.maskmaps[mask,s,k]
        return block.orient(table[mask],j,s,k)
    new=np.empty_like(table)
    for mask in range(16):
        for i,(p,children) in enumerate(prog):
            cur=None
            for t,child in enumerate(children):
                b=part(mask | (1<<((p+t)%4)),*child)
                cur=b if cur is None else product(cur,b)
            new[mask,i]=cur
    return new


def combine(table,prog,block,force):
    @lru_cache(None)
    def part(j,s,k):
        return block.orient(table,j,s,k)
    new=np.empty_like(table)
    for i,(p,children) in enumerate(prog):
        a=part(*children[0])
        for t,c in enumerate(children[1:]):
            b=part(*c)
            if force:
                g=block.gates[(p+t)%4]
                a=product(a[:,g],b[g,:])
            else:
                a=product(a,b)
        new[i]=a
    return new


def outer_cycle(table,prog,block,lengths,top,limit):
    for _ in range(block.width):
        table=combine(table,prog,block,False)
    table=np.stack([translate(mat,-v) for mat,v in zip(table,lengths)])
    prev=[]
    for h in range(limit+1):
        delta=int(table[top,0,-1])
        if delta:
            return 'difference',h,delta
        if len(prev)==2 and np.array_equal(prev[0],table):
            return 'cycle',h-2,h
        finite=table[table!=INF]
        assert np.max(np.abs(finite))<10**6
        prev=(prev+[table])[-2:]
        table=combine(table,prog,block,True)
    return 'range',limit


def check(width,limit=32):
    rows=json.loads(Path(__file__).with_name('hanoi_rules.json').read_text())
    ds,kids,top,_,_=inspect(rows)
    prog=compile_rules(rows)
    lengths=[0]*len(rows)
    for _ in range(width):
        lengths=[d+sum(lengths[j] for j in cs) for d,cs in zip(ds,kids)]
    block=Block(width)
    table=np.stack([np.stack([d]*len(rows)) for d in block.static])
    prev=[]
    for b in range(limit+1):
        if len(prev)==2 and np.array_equal(prev[0],table):
            print('fixed smaller disk cycle',width,b-2,b,flush=True)
            return
        result=outer_cycle(table[0],prog,block,lengths,top,limit)
        print('free',width,'smaller',b,'larger',*result,flush=True)
        if result[0]=='difference':
            return
        prev=(prev+[table])[-2:]
        table=small_step(table,prog,block)
    print('no smaller disk cycle through',limit,flush=True)


if __name__=='__main__':
    for arg in sys.argv[1:]:
        check(int(arg))
