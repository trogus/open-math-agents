"""Enumerate the spectral bands exactly with rationally certified logarithm bounds."""

from bisect import bisect_left, bisect_right
from fractions import Fraction
from functools import lru_cache
from itertools import product
from math import prod
import argparse
import json

from boomerang_spectrum import factors, local_run_cap

SCALE = 1 << 64


def log_interval(x, y):
    """Bounds for log(x/y) from the atanh series, with 1 <= x/y <= 2."""
    a = Fraction(x-y, x+y)
    power = a
    lower = Fraction()
    for j in range(40):
        lower += 2*power/(2*j+1)
        power *= a*a
    return lower, lower + 2*power/(81*(1-a*a))


@lru_cache(maxsize=None)
def log_grid(p):
    j = p.bit_length()-1
    a,b = log_interval(p,2**j)
    c,d = log_interval(2,1)
    lower, upper = SCALE*(a+j*c), SCALE*(b+j*d)
    return lower.__floor__(), upper.__ceil__()


def rows(primes, length):
    for exps in product(*(range(-e*length,e*length+1) for p,e in primes)):
        yield sum(z*log_grid(p)[0] for z,(p,e) in zip(exps,primes)), exps


def scan(b, max_rows):
    n = b*(b+1)
    ps = factors(n)
    if any(p**e >= b for p,e in ps):
        return []
    penalty = sum(p**e-1 for p,e in ps)
    limit = 2*(((2*b+2-penalty)//2)//2)
    if limit < 4:
        return []
    # Balance the number of exponent tuples; only the smaller half is stored.
    left,right = [],[]
    sizes = [1,1]
    for p,e in sorted(ps,key=lambda t: -t[1]):
        j = int(sizes[1] < sizes[0])
        (left,right)[j].append((p,e))
        sizes[j] *= 2*limit*e+1
    if sizes[0]<sizes[1]:
        left,right=right,left
    if max(sizes)>max_rows:
        return None
    small = sorted(rows(right,limit))
    keys = [v for v,exps in small]
    error = sum(limit*e*(log_grid(p)[1]-log_grid(p)[0]) for p,e in ps)
    top = SCALE*(b-1)//n + error
    result=[]
    for a, le in rows(left,limit):
        begin=bisect_left(keys,-error-a)
        end=bisect_right(keys,top-a)
        for j in range(begin,end):
            v,re = small[j]
            key = a+v
            # lambda is in [exp(s/n - (s/n)^3/24), exp(s/n)].
            # Both endpoints for ceil(n log(lambda)) are included.
            first = max(1,-((-(key-error)*n)//SCALE))
            last = min(b-1,-((-(key+error)*n)//SCALE))
            for s in range(first,last+1):
                if 24*n*n*(s*SCALE-n*(key+error)) > SCALE*s**3:
                    continue
                signed = list(zip(left+right,le+re))
                height=max((abs(z)+e-1)//e for (p,e),z in signed)
                max_runs = min(2*s-penalty,2*b+2-2*s)
                if max_runs<4 or height>min(2*(max_runs//2),max_runs-1):
                    continue
                u=prod(p**z for (p,e),z in signed if z>0)
                den=prod(p**(-z) for (p,e),z in signed if z<0)
                if u<=den or n*(u-den)//den != s:
                    continue
                excess=n*n*(u-den)**2-s*s*u*den
                if excess<0 or 12*(30*n*n-s*s)*excess>30*s**4*u*den:
                    continue
                if height+1 > local_run_cap(n,b,s,u,den,ps):
                    continue
                result.append((s,u,den,2*(max_runs//2)))
    return sorted(result)


if __name__ == "__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("start",type=int)
    parser.add_argument("stop",type=int)
    parser.add_argument("--max-rows",type=int,default=10000000)
    args=parser.parse_args()
    for b in range(args.start,args.stop+1):
        print(json.dumps({"b":b,"candidates":scan(b,args.max_rows)}),flush=True)
