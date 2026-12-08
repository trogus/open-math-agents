"""Find all sign assignments for which the internal weight is a rational function."""

from collections import defaultdict
from fractions import Fraction as F
from itertools import product
from math import lcm


def delta(start,end,step,h):
    change = defaultdict(F)
    for (slope,offset),sign in [(end,1),(start,-1)]:
        for i in range(slope*h//step):
            # end gains edges beginning at the old end; start loses initial edges.
            root=F(-2*(offset+i*step)-step,2*slope)
            change[root]-=F(sign,2*slope*step)
    return change


def rational_families(runs,h):
    deltas=[delta(a,b,d,h) for a,b,d in runs]
    residues=sorted({r%h for row in deltas for r in row})
    def summary(ds):
        out=[]
        for row in ds:
            out.append(tuple(sum(v for r,v in row.items() if r%h==i) for i in residues))
        return out
    rows=summary(deltas)
    def halves(rs,orient):
        for signs in product((1,-1),repeat=len(rs)):
            if orient and signs[0]<0:continue
            v=tuple(sum(s*r[i] for s,r in zip(signs,rs)) for i in range(len(residues)))
            yield v,signs
    k=len(rows)//2
    left=defaultdict(list)
    for v,s in halves(rows[:k],True):left[v].append(s)
    for v,s in halves(rows[k:],False):
        for l in left[tuple(-i for i in v)]:
            signs=l+s
            d=defaultdict(F)
            for sign,row in zip(signs,deltas):
                for r,w in row.items():d[r]+=sign*w
            coeff={}
            for rem in residues:
                roots=sorted(r for r in d if r%h==rem)
                r=roots[0];w=F(0)
                while r<=roots[-1]:
                    if w:coeff[r]=w
                    w+=d[r]
                    r+=h
                assert not w
            # Calculate the additive constant at a regular interior value.
            M=4*h
            def val(a):return a[0]*M+a[1]
            total=F()
            for (a,b,step),sign in zip(runs,signs):
                total+=sign*sum(F(1,i*i-(i+step)**2) for i in range(val(a),val(b),step))
            const=total-sum(w/(M-r) for r,w in coeff.items())
            yield signs,const,coeff


def uniform(lo,hi,res=0):
    low=[((0,r),(1,-((res-r)%lo)),lo) for r in range(1,lo+1)]
    up=[((1,r),(2,-((res-r)%hi)),hi) for r in range(1,hi+1)]
    return low+up


def dyadic(r,step,limit):
    yield [(r,step)]
    if step<limit:
        for left in dyadic(r,2*step,limit):
            for right in dyadic(r+step,2*step,limit):
                yield left+right


def scan(limit):
    parts=list(dyadic(1,1,limit))
    for lo in parts:
        for hi in parts:
            runs=[((0,r),(1,-((-r)%d)),d) for r,d in lo]
            runs += [((1,r),(2,-((-r)%d)),d) for r,d in hi]
            for sig,const,coeff in rational_families(runs,limit):
                yield runs,sig,const,coeff


if __name__=='__main__':
    for a in range(1,10):
        for b in range(1,10):
            if a+b>14:continue
            h=lcm(a,b)
            res=list(rational_families(uniform(a,b),h))
            if res:print(a,b,len(res),res[:1],flush=True)
