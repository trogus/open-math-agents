"""Independent rational certificate for c=2,3. No logarithms or path searches."""

from bisect import bisect_left, bisect_right
from fractions import Fraction
from itertools import product

from boomerang_cofactors import exceptional
from boomerang_spectrum import factors


def block_penalty(n, s, ps, u=1, v=1):
    powers = [p**e for p,e in ps]
    result = sum(q-1 for q in powers)
    for (p,e),q in zip(ps,powers):
        if q > s:
            return None
        if s//q > 3:
            continue
        # With no light run, the unit case has no block requirement.
        if u%p and v%p and all(z*q<=s for z in powers if z!=q):
            continue
        choices = [1] if u%p==0 else [-1] if v%p==0 else [1,-1]
        costs = []

        def extend(x,y,j,left,right,path):
            if x%p==0:
                missed = [z for z in powers if all(a%z for a in path)]
                costs.append(sum(a-1 for a in path)+sum(z-1 for z in missed))
                return
            for t in range(1,(s-left)//q+1):
                extend((j*t*x+y*(n//q))%p,(x*(n//q))%p,j,
                       right,left+q*t,path+[q*t])

        for sign in choices:
            for bottom in [0,1]:
                extend(1,bottom,sign,0,0,[])
        if not costs:
            return None
        result=max(result,min(costs))
    return result


def balanced_halves(ps, limit):
    sides=[[],[]]
    sizes=[1,1]
    for p,e in sorted(ps,key=lambda z:-z[1]):
        i=sizes.index(min(sizes))
        sides[i].append((p,e))
        sizes[i]*=2*e*limit+1
    return sides


def half_rows(side,limit):
    arrays=[[(Fraction(p)**i,(abs(i)+e-1)//e) for i in range(-limit*e,limit*e+1)]
            for p,e in side]
    for row in product(*arrays):
        value=Fraction(1)
        height=0
        for scale,k in row:
            value*=scale
            height=max(k,height)
        yield value,height


def certificate(b):
    n=b*(b+1)
    ps=factors(n)
    penalty=block_penalty(n,b-1,ps)
    if penalty is None:
        return 0,0
    bound=(2*b+2-penalty)//2
    limit=2*(bound//2)
    left,right=balanced_halves(ps,limit)
    rows=sorted(half_rows(right,limit))
    keys=[t for t,h in rows]
    spectral=0
    survivors=0
    for val,h in half_rows(left,limit):
        start=bisect_left(keys,1/val)
        end=bisect_right(keys,Fraction(n+b,n)/val)
        for idx in range(start,end):
            x,hh=rows[idx]
            lam=val*x
            u,v=lam.as_integer_ratio()
            s=n*(u-v)//v
            if not 1<=s<b:
                continue
            diff=n*n*(u-v)**2-s*s*u*v
            if diff<0 or 12*(30*n*n-s*s)*diff>30*s**4*u*v:
                continue
            rmin=max(4,1+h,1+hh)
            if rmin>min(2*b+2-2*s,2*s-penalty):
                continue
            spectral+=1
            cost=block_penalty(n,s,ps,u,v)
            if cost is not None and rmin<=2*s-cost:
                survivors+=1
    return spectral,survivors


if __name__=="__main__":
    from math import lcm
    for c in (2,3):
        primes=set(exceptional(c))
        assert (lcm(*range(1,c))+1)//c < 2
        print("cofactor",c,"exceptional primes",sorted(primes),flush=True)
        for b in sorted({c*p-k for p in primes for k in (0,1)}):
            spectral,survivors=certificate(b)
            print("b",b,"spectral candidates",spectral,"surviving",survivors,flush=True)
            assert survivors==0
