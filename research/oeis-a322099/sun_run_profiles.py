"""Solve exact cover and discrete-residue constraints for arithmetic runs."""

from fractions import Fraction
from collections import defaultdict
from math import lcm
from ortools.sat.python import cp_model
from sun_run_families import delta
import sys


def profiles(h,slopes,res=0,seconds=15,number=10):
    mod=cp_model.CpModel()
    conditions=defaultdict(list)
    rows=[]
    for lo,hi in zip(slopes,slopes[1:]):
        covering=defaultdict(list)
        for d in range(1,h+1):
            if h%d:continue
            for r in range(1,d+1):
                run=((lo,r),(hi,-(((hi-lo)*res-r)%d)),d)
                plus=mod.new_bool_var(f'p{len(rows)}')
                minus=mod.new_bool_var(f'm{len(rows)}')
                for k in range(r-1,h,d):covering[k]+=[plus,minus]
                rr=defaultdict(Fraction)
                for root,w in delta(*run,h).items():rr[root%h]+=w
                for root,w in rr.items():
                    if w:conditions[root].append((w,plus-minus))
                rows.append((run,plus,minus))
        for opts in covering.values():mod.add_exactly_one(opts)
    for condition in conditions.values():
        L=lcm(*(w.denominator for w,x in condition))
        mod.add(sum(int(L*w)*x for w,x in condition)==0)
    # Include one of a profile and its complete reversal.
    mod.add(sum(p for ((lo,r),_,d),p,m in rows if lo==0 and r==1)==1)
    mod.minimize(sum(p+m for run,p,m in rows))
    cp=cp_model.CpSolver()
    cp.parameters.max_time_in_seconds=seconds
    cp.parameters.num_search_workers=3
    for i in range(number):
        st=cp.solve(mod)
        if st not in (cp_model.OPTIMAL,cp_model.FEASIBLE):
            print('finish',h,slopes,cp.status_name(st),flush=True)
            return
        used=[(run,1 if cp.value(p) else -1) for run,p,m in rows if cp.value(p) or cp.value(m)]
        yield used
        selected=[x for run,p,m in rows for x in [p,m] if cp.value(x)]
        mod.add(sum(selected)<len(selected))


def boundary_problem(profile,h,low,middle,high):
    from sun_affine_runs import weight
    ds=defaultdict(Fraction)
    for (a,b,step),sign in profile:
        for r,w in delta(a,b,step,h).items():ds[r]+=sign*w
    coeff=defaultdict(Fraction)
    for rem in set(r%h for r in ds):
        roots=sorted(r for r in ds if r%h==rem)
        r=roots[0]; w=0
        while r<=roots[-1]:
            if w:coeff[r,1]=w
            w+=ds[r]
            r+=h
        assert w==0
    M=4*h
    whole=sum(sign*sum(Fraction(1,i*i-(i+d)**2) for i in range(a[0]*M+a[1],b[0]*M+b[1],d))
              for (a,b,d),sign in profile)
    coeff['constant']=whole-sum(w/(M-r) for (r,_),w in coeff.items())
    maxs=max(b[0] for (a,b,d),sgn in profile)
    def trim(s):return low if s==0 else high if s==maxs else middle
    blocks=[]
    for (a,b,step),sgn in profile:
        if sgn==-1:a,b,step=b,a,-step
        for _ in range(trim(a[0])):
            nxt=a[0],a[1]+step
            for key,c in weight(a,nxt).items():coeff[key]-=c
            blocks.append((a,a));a=nxt
        for _ in range(trim(b[0])):
            prv=b[0],b[1]-step
            for key,c in weight(prv,b).items():coeff[key]-=c
            blocks.append((b,b));b=prv
        blocks.append((a,b))
    return blocks,coeff


if __name__=='__main__':
    for args in sys.argv[1:]:
        h,*sc=map(int,args.split(','))
        for u in profiles(h,sc,number=3):
            print('profile',h,sc,len(u),u,flush=True)
