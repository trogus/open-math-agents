"""Exact integer circuit models for Sun's square-difference problem."""

from collections import Counter, defaultdict
from fractions import Fraction
from math import lcm
from pathlib import Path
import json
import sys

from ortools.sat.python import cp_model
from sympy import factorint, nextprime


def periodic(p, jump, seconds):
    model = cp_model.CpModel()
    arcs, terms, first = [], [], []
    groups = defaultdict(list)
    for i in range(p):
        for d in range(-jump, jump+1):
            if d%p == 0:
                continue
            x = model.new_bool_var(f'e{i}_{d}')
            arcs.append((i,(i+d)%p,x))
            terms.append((d,x))
            groups[(2*i+d)%(2*p)].append((d,x))
            if i==0 and d%2:
                first.append(x)
    arcs_by_pair = defaultdict(list)
    for i,j,x in arcs:
        arcs_by_pair[i,j].append(x)
    simple_arcs = []
    for (i,j),xs in arcs_by_pair.items():
        selected = model.new_bool_var(f'arc{i}_{j}')
        model.add(sum(xs)==selected)
        simple_arcs.append((i,j,selected))
    model.add_circuit(simple_arcs)
    model.add(sum(first)==1)
    model.add(sum(d*x for d,x in terms)==p)
    for cls,row in groups.items():
        L = lcm(*(abs(d) for d,x in row))
        if L*len(row)<2**28:
            model.add(sum((L//d)*x for d,x in row)==0)
        else:
            mods = [q**e for q,e in factorint(L).items()]+[int(nextprime(jump))]
            for mod in mods:
                q = model.new_int_var(0,len(row),f'q{cls}_{mod}')
                model.add(sum(((L//d)%mod)*x for d,x in row)==q*mod)
    solver = cp_model.CpSolver()
    solver.parameters.num_search_workers = 3
    solver.parameters.max_time_in_seconds = seconds
    status=solver.solve(model)
    print('period',p,'jump',jump,solver.status_name(status),flush=True)
    if status in (cp_model.OPTIMAL,cp_model.FEASIBLE):
        succ={i:d for (i,j,x),(d,_) in zip(arcs,terms) if solver.value(x)}
        path=[0]
        for _ in range(p):
            k=path[-1]
            path.append(k+succ[k%p])
        assert sorted(k%p for k in path[:-1])==list(range(p)) and path[-1]==p
        coeff=defaultdict(Fraction)
        for i,d in succ.items():
            coeff[(2*i+d)%(2*p)]+=Fraction(1,d)
        assert not any(coeff.values())
        print('verified periodic path',path,flush=True)


def finite(n,seconds,outdir):
    seed = [4,5,2,7,3,1,6,8] if n%2==0 else [4,1,9,3,5,2,7,8,6]
    target=Counter()
    for a,b in zip(seed,seed[1:]):
        target[abs(a*a-b*b)]+=1 if a>b else -1
    pairs=defaultdict(list)
    for a in range(2,n+1):
        for b in range(1,a):
            pairs[a*a-b*b].append((a,b))
    model=cp_model.CpModel()
    arcs=[(seed[-1]-1,seed[0]-1,model.new_constant(1))]
    for d,choices in pairs.items():
        terms=[]
        for a,b in choices:
            for i,j,s in [(a,b,1),(b,a,-1)]:
                if len(choices)==1 and target[d]!=s:
                    continue
                if i==seed[-1] or j==seed[0]:
                    continue
                x=model.new_bool_var(f'e{i}_{j}')
                arcs.append((i-1,j-1,x))
                terms.append(s*x)
        model.add(sum(terms)==target[d])
    model.add_circuit(arcs)
    solver=cp_model.CpSolver()
    solver.parameters.max_time_in_seconds=seconds
    solver.parameters.num_search_workers=3
    status=solver.solve(model)
    print('size',n,solver.status_name(status),flush=True)
    if status not in (cp_model.OPTIMAL,cp_model.FEASIBLE):return
    succ={i+1:j+1 for i,j,x in arcs if solver.value(x)}
    path=[seed[0]]
    while path[-1]!=seed[-1]:
        path.append(succ[path[-1]])
    assert sorted(path)==list(range(1,n+1))
    assert sum(Fraction(1,a*a-b*b) for a,b in zip(path,path[1:]))==0
    (Path(outdir)/f'witness-{n}.json').write_text(json.dumps(path),encoding='utf8')


if __name__=='__main__':
    if sys.argv[1]=='period':
        for p in map(int,sys.argv[4:]):
            periodic(p,int(sys.argv[2]),float(sys.argv[3]))
    elif sys.argv[1]=='finite':
        for n in map(int,sys.argv[4:]):
            finite(n,float(sys.argv[3]),sys.argv[2])
