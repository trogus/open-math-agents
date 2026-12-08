"""Optimal free-disk insertions allowing every swap of disjoint large moves."""
import json
from pathlib import Path
import sys

import numpy as np

from hanoi_certificate import inspect
from hanoi_shortcuts import compile_rules, geometry


def tropical(a, b):
    # Rank-one matrices need one ordinary minimum per endpoint.
    if np.array_equal(a, a[:, [0]] + a[[0], :] - a[0, 0]):
        return a[:, [0]] - a[0, 0] + np.min(a[0, :, None] + b, axis=0)
    if np.array_equal(b, b[:, [0]] + b[[0], :] - b[0, 0]):
        return np.min(a + b[:, 0], axis=1)[:, None] + b[[0], :] - b[0, 0]
    res = a[:, [0]] + b[[0], :]
    for j in range(1, a.shape[1]):
        np.minimum(res, a[:, [j]] + b[[j], :], out=res)
    return res


def edge_actual(e, sign, shift):
    return (e-shift)%4 if sign==1 else (shift-1-e)%4


def add_atom(parts, atom):
    if parts and isinstance(parts[-1],tuple) and (parts[-1][0]-atom[0])%2==0:
        old = parts.pop()
        assert len(old)==len(atom)==1 and old!=atom
        atom = tuple(sorted(old+atom))
    parts.append(atom)


class FreeDisks:
    def __init__(self, width):
        self.dist, self.gates, self.perms = geometry(width)

    def edge(self, a, e):
        pts = self.gates[e]
        return 1+tropical(a[:, pts], self.dist[pts, :])

    def apply(self, a, part):
        if not isinstance(part,tuple):
            return tropical(a,part)
        if len(part)==1:
            return self.edge(a,part[0])
        e,f = part
        return np.minimum(self.edge(self.edge(a,e),f),self.edge(self.edge(a,f),e))

    def evaluate(self, parts):
        acc = self.dist
        for part in parts:
            acc = self.apply(acc,part)
        return acc


def literal_words(program, depth):
    words = [[] for _ in program]
    for _ in range(depth):
        new = []
        for origin, children in program:
            word = []
            for i,(j,sign,k) in enumerate(children):
                if i:
                    word.append((origin+i-1)%4)
                word.extend(edge_actual(e,sign,k) for e in words[j][::sign])
            new.append(word)
        words = new
    return words


def parts_of(word):
    parts = []
    for e in word:
        add_atom(parts,(e,))
    return parts


def transform(item, sign, shift, perms):
    first, middle, last = item
    if sign==-1:
        first,last = last,first
        middle = middle.T
    idx = perms[sign,shift]
    def mapped(atom):
        return tuple(sorted(edge_actual(e,sign,shift) for e in atom))
    return mapped(first), middle[np.ix_(idx,idx)], mapped(last)


def advance(summaries,program,free):
    new = []
    for origin, children in program:
        parts = []
        for i,(j,sign,k) in enumerate(children):
            if i:
                add_atom(parts,((origin+i-1)%4,))
            first,middle,last = transform(summaries[j],sign,k,free.perms)
            add_atom(parts,first)
            parts.append(middle)
            add_atom(parts,last)
        middle = free.evaluate(parts[1:-1]) - (len(children)-1)
        new.append((parts[0],middle,parts[-1]))
    return new


def same(a,b):
    return all(u==x and v==y and np.array_equal(m,n)
               for (u,m,v),(x,n,y) in zip(a,b))


def check(width):
    rows=json.loads(Path(__file__).with_name('hanoi_rules.json').read_text())
    ds,kids,top,_,_=inspect(rows)
    prog=compile_rules(rows)
    free=FreeDisks(width)
    v=[0]*len(rows)
    def step(v):
        return [d+sum(v[c] for c in cs) for d,cs in zip(ds,kids)]
    for _ in range(width):
        v=step(v)
    for h in range(7):
        words=literal_words(prog,h)
        cost=int(free.evaluate(parts_of(words[top]))[0,-1])
        if cost!=v[top]:
            return 'difference',h,cost-v[top]
        if h<6:
            v=step(v)
    summaries=[]
    for w,nominal in zip(words,v):
        parts=parts_of(w)
        assert len(parts)>=3
        summaries.append((parts[0],free.evaluate(parts[1:-1])-nominal,parts[-1]))
    past=[]
    for h in range(6,42):
        assert all(int(np.abs(mid).max()) < 10**8 for _,mid,_ in summaries)
        delta=int(free.evaluate(summaries[top])[0,-1])
        if delta:
            return 'difference',h,delta
        if len(past)==2 and same(past[0],summaries):
            return 'cycle',h-2,h
        past=(past+[summaries])[-2:]
        summaries=advance(summaries,prog,free)
    return 'range',41


if __name__=='__main__':
    for arg in sys.argv[1:]:
        width=int(arg)
        print(width,check(width),flush=True)
