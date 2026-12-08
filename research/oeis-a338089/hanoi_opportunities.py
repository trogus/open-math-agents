"""Compute the ordered lists of available edges for any number of larger disks."""
import json
from functools import lru_cache
from pathlib import Path

from hanoi_commutations import edge_actual
from hanoi_shortcuts import compile_rules


def available(blocked):
    return sum(1<<e for e in range(4) if not blocked & ((1<<e)|(1<<((e+1)%4))))


def append(out, mask):
    if not mask:
        return
    while out and out[-1] & ~mask == 0:
        out.pop()
    if not out or mask & ~out[-1]:
        out.append(mask)


def advance(t,prog):
    @lru_cache(None)
    def child(mask,j,s,k):
        occ=sum(1<<((s*p+k)%4) for p in range(4) if mask>>p&1)
        word=t[occ][j][::s]
        return [sum(1<<edge_actual(e,s,k) for e in range(4) if x>>e&1) for x in word]
    result=[]
    for mask in range(16):
        row=[]
        for start,cs in prog:
            out=[]
            for i,c in enumerate(cs):
                for x in child(mask | (1<<((start+i)%4)),*c):
                    append(out,x)
            row.append(tuple(out))
        result.append(row)
    return result


def certificate():
    rows=json.loads(Path(__file__).with_name('hanoi_rules.json').read_text())
    prog=compile_rules(rows)
    t=[[((available(m),) if available(m) else ())]*len(prog) for m in range(16)]
    past=[]
    for b in range(25):
        print(b, max(len(w) for row in t for w in row),sum(map(len,t[0])),flush=True)
        if len(past)==2 and t==past[0]:
            return b-2,b
        past=(past+[t])[-2:]
        t=advance(t,prog)
    return None


if __name__=='__main__':
    print('universal opportunity cycle',certificate())
