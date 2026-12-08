"""Search exact boundary corrections to the eleven-run construction on A322099."""

from collections import defaultdict
from fractions import Fraction as F
from math import lcm
import sys

from ortools.sat.python import cp_model
from sympy import factorint, nextprime


def weight(x,y):
    a,b=x
    c,d=y
    u,v=a-c,b-d
    w,z=a+c,b+d
    if not u and not w:
        return {'constant':F(1,v*z)}
    if not u:
        return {(F(-z,w),1):F(1,v*w)}
    if not w:
        return {(F(-v,u),1):F(1,u*z)}
    r,t=F(-v,u),F(-z,w)
    if r==t:
        return {(r,2):F(1,u*w)}
    h=1/(u*w*(r-t))
    return {(r,1):h,(t,1):-h}


def blocks_for(residue,low,middle,high):
    # M is even. Labels run from 1 to 2M.
    core=defaultdict(F,{'constant':F(7,192)})
    for r,c in [(3,1),(2,-1),(1,1),(0,-2),(-2,2)]:
        core[F(r),1]=F(c,16)
    blocks=[]
    def cut(start,end,step,left,right):
        for _ in range(left):
            nxt=(start[0],start[1]+step)
            for key,value in weight(start,nxt).items():
                core[key]-=value
            blocks.append((start,start))
            start=nxt
        for _ in range(right):
            prev=(end[0],end[1]-step)
            for key,value in weight(prev,end).items():
                core[key]-=value
            blocks.append((end,end))
            end=prev
        blocks.append((start,end))
    for r in range(1,9):
        bottom=(0,r)
        top=(1,-((residue-r)%8))
        if r%2:
            cut(bottom,top,8,low,middle)
        else:
            cut(top,bottom,-8,middle,low)
    cut((2,-1),(1,1),-2,high,middle)
    for k in [2,4]:
        cut((1,k),(2,-((residue-k)%4)),4,middle,high)
    return blocks,core


def solve(residue,low,middle,high,seconds,match_constant=True,custom=None):
    blocks,core=custom if custom is not None else blocks_for(residue,low,middle,high)
    m=len(blocks)
    mod=cp_model.CpModel()
    arcs=[]
    eqs=defaultdict(list)
    for i,(_,end) in enumerate(blocks):
        for j,(start,_) in enumerate(blocks):
            if i==j:continue
            x=mod.new_bool_var(f'e{i}_{j}')
            arcs.append((i,j,x))
            for k,c in weight(end,start).items():
                eqs[k].append((c,x))
        for i1,i2 in [(i,m),(m,i)]:
            arcs.append((i1,i2,mod.new_bool_var(f'e{i1}_{i2}')))
    mod.add_circuit(arcs)
    for num,key in enumerate(set(eqs)|set(core)):
        if key=='constant' and not match_constant:
            continue
        row=eqs[key]
        const=core[key]
        L=lcm(const.denominator,*(c.denominator for c,x in row))
        cs=[(int(c*L),x) for c,x in row]
        v=int(const*L)
        size=abs(v)+sum(abs(i) for i,x in cs)
        if size<2**28:
            mod.add(sum(i*x for i,x in cs)==-v)
            continue
        final=int(nextprime(max(2,size//L+1)))
        while L%final==0:
            final=int(nextprime(final))
        for q in [int(p**e) for p,e in factorint(L).items()]+[final]:
            t=mod.new_int_var(0,len(cs)+1,f'q{num}_{q}')
            mod.add(sum((i%q)*x for i,x in cs)+v%q==q*t)
    cp=cp_model.CpSolver()
    cp.parameters.num_search_workers=3
    cp.parameters.max_time_in_seconds=seconds
    status=cp.solve(mod)
    print((residue,low,middle,high),m,cp.status_name(status),flush=True)
    if status in (cp_model.OPTIMAL,cp_model.FEASIBLE):
        nxt={i:j for i,j,x in arcs if cp.value(x)}
        ordered=[]
        v=nxt[m]
        while v!=m:
            ordered.append(blocks[v])
            v=nxt[v]
        assert len(ordered)==m
        for (_,end),(start,_) in zip(ordered,ordered[1:]):
            for k,c in weight(end,start).items():core[k]+=c
        assert not any(v for k,v in core.items() if match_constant or k!='constant')
        print('SYMBOLIC',str(core['constant']),ordered,flush=True)
        return ordered


if __name__=='__main__':
    for dims in sys.argv[2:]:
        solve(*map(int,dims.split(',')),float(sys.argv[1]))
