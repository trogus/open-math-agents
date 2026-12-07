"""Positive-control comparisons with direct balanced words and run templates."""

from fractions import Fraction
from itertools import combinations, groupby

from boomerang_blocks import constrained_templates, ending, extreme
from boomerang_family_check import block_penalty
from boomerang_spectrum import factors, local_run_cap


def run():
    hits=0
    for n in range(2,11):
        ps=factors(n)
        for s in range(1,7):
            for upper in combinations(range(2*s),s):
                word=tuple(i in upper for i in range(2*s))
                x=y=Fraction(1)
                for op in word:
                    if op:
                        x+=y/n
                    else:
                        y+=x/n
                if x!=y:
                    continue
                hits+=1
                runs=tuple(len(list(g)) for _,g in groupby(word))
                r=len(runs)
                u,v=x.as_integer_ratio()
                assert Fraction(ending(n,runs)[0],n**r)==x
                assert n*n*(u-v)**2>=s*s*u*v
                large_b=2*s+r
                assert local_run_cap(n,large_b,s,u,v,ps)>=r
                cost=block_penalty(n,s,ps,u,v)
                assert cost is not None and 2*s-cost>=r
                templates=constrained_templates(n,s,u,v,r,ps)
                assert any(all(a in (0,b) for a,b in zip(t,runs)) for t in templates)
    assert hits==12
    checks=0
    n=30
    for s in range(1,6):
        for upper in combinations(range(2*s),s):
            if upper[0]!=0:
                continue
            runs=tuple(len(list(g)) for _,g in groupby(j in upper for j in range(2*s)))
            x,y=ending(n,runs)
            for fixed in (0,1,2):
                template=tuple(a if (j+1)%3==fixed else 0 for j,a in enumerate(runs))
                x0,y0=ending(n,extreme(template,s,True))
                x1,y1=ending(n,extreme(template,s,False))
                assert x0<=x<=x1 and y1<=y<=y0
                checks+=1
    print(hits,"enumerated positive returns passed;",checks,"coordinate bounds passed")


if __name__=="__main__":
    run()
