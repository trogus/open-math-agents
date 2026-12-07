"""Exact necessary eigenvalue search for shorter returns in OEIS A256174."""

from bisect import bisect_right
from fractions import Fraction
from itertools import product
from math import prod
from functools import lru_cache
from heapq import heappop, heappush
import argparse


def factors(n):
    result = []
    p = 2
    while p * p <= n:
        e = 0
        while n % p == 0:
            n //= p
            e += 1
        if e:
            result.append((p, e))
        p = 3 if p == 2 else p + 2
    if n > 1:
        result.append((n, 1))
    return result


def exponent_half(part, length):
    choices = []
    for p, e in part:
        choices.append([(Fraction(p) ** i, (abs(i)+e-1)//e)
                        for i in range(-length*e, length*e+1)])
    return sorted((prod((v for v, r in row), start=Fraction(1)), max((r for v, r in row), default=0))
                  for row in product(*choices))


@lru_cache(maxsize=None)
def kill_cost(n, s, p, e, sign, start):
    """Cost of one consecutive heavy block ending at the zero direction."""
    q = p**e
    cap = s//q
    if cap > 12:
        return q-1
    others = [l**f for l,f in factors(n) if l != p]
    scale = sign * pow(n//q, -1, p)
    # Projective x/y is an integer mod p; p represents infinity.
    queue = [(0, start, 0, 0)]
    seen = set()
    while queue:
        cost, x, left, right = heappop(queue)
        if x == 0:
            return cost
        key = x, left, right
        if key in seen:
            continue
        seen.add(key)
        inverse = 0 if x == p else pow(x, -1, p)
        for t in range(1,cap-left+1):
            y = (inverse + scale*t) % p
            # Other maximal prime powers covered inside this block must
            # be discounted when its cost is added to their baseline.
            weight = q*t-1-sum(other-1 for other in others if t % other == 0)
            heappush(queue,(cost+weight,y,right,left+t))
    return 2*s+1


def local_run_cap(n,b,s,u,v,primes):
    penalty = sum(p**e-1 for p,e in primes)
    cap = min(2*s-penalty, 2*b+2-2*s)
    bonuses = []
    rmin = 1
    for p,e in primes:
        z = u if u%p==0 else v
        height = 0
        while z%p==0:
            z //= p
            height += 1
        rmin = max(rmin,1+(height+e-1)//e)
    for p,e in primes:
        q = p**e
        other_cost = penalty-(q-1)
        if u%p==0 or v%p==0:
            sign = 1 if u%p==0 else -1
            cost = min(kill_cost(n,s,p,e,sign,1),kill_cost(n,s,p,e,sign,p))
            upper = 2*s-other_cost-cost
            bonuses.append((q,max(0,cost-(q-1))))
        else:
            # With a nonheavy run and a unit eigenvalue, both directions
            # must be killed. An interior vanishing continuant works in
            # either direction. Otherwise both boundary blocks are needed.
            interior = kill_cost(n,s,p,e,1,p)
            edges = kill_cost(n,s,p,e,1,1)+kill_cost(n,s,p,e,-1,1)
            cost = min(interior,edges)
            all_heavy_impossible = rmin>2*(s//q) or any(
                l!=p and q*l**f>s for l,f in primes)
            upper = 2*s-other_cost-cost
            if all_heavy_impossible:
                bonuses.append((q,max(0,cost-(q-1))))
            else:
                upper = max(upper,2*(s//q))
        cap = min(cap,upper)
    # Blocks for two prime powers cannot overlap if their product exceeds
    # the entire addition budget of their run's parity.
    bonuses.sort()
    for i,(q,extra) in enumerate(bonuses):
        disjoint = extra + sum(z for a,z in bonuses[i+1:] if a*q>s)
        cap=min(cap,2*s-penalty-disjoint)
    return cap


def short_candidates(b, box_limit):
    n = b * (b+1)
    primes = factors(n)
    # For each maximal prime power q dividing n, some run is divisible by q.
    # Otherwise all the locally normalized run matrices reduce to nonzero
    # multiples of diag(1,0), which cannot fix the direction (1,1).
    # Coprime powers assigned to the same run cost at least the sum of q-1.
    penalty = sum(p**e - 1 for p, e in primes)
    # A reduced word has 2s additions, r positive runs and r-1 reciprocals.
    # Its trace only has terms of even degree. The largest even degree
    # is at most min(2s, 2b+2-2s) <= b+1.
    rlimit = (2*b+2-penalty)//2
    if rlimit < 4:
        return []
    length = 2*(rlimit//2)
    halves = [[], []]
    sizes = [1, 1]
    for p, e in sorted(primes, key=lambda pe: -pe[1]):
        side = int(sizes[1] < sizes[0])
        halves[side].append((p, e))
        sizes[side] *= 2*length*e+1
    if max(sizes) > box_limit:
        return None
    left, right = [exponent_half(h, length) for h in halves]
    values = [v for v, limit in right]
    candidates = []
    for x, xlim in left:
        low = bisect_right(values, 1/x)
        high = bisect_right(values, Fraction(n+b, n)/x)
        for j in range(low,high):
            y, ylim = right[j]
            lam = x*y
            u, v = lam.numerator, lam.denominator
            s = n*(u-v)//v
            if not 1 <= s < b:
                continue
            max_runs = min(2*s-penalty, 2*b+2-2*s)
            max_degree = 2*(max_runs//2)
            # One coordinate in the forward and reverse recurrences has seen
            # only r-1 runs at the endpoint, which bounds both denominators.
            if max_runs < 4 or max(xlim,ylim) > min(max_degree,max_runs-1):
                continue
            # n^2 (lambda+lambda^-1-2) - s^2 times uv.
            excess = n*n*(u-v)**2 - s*s*u*v
            if excess < 0:
                continue
            # 2 cosh(s/n)-2 <= (s/n)^2 + (s/n)^4/(12*(1-(s/n)^2/30)).
            if 12*(30*n*n-s*s)*excess > 30*s**4*u*v:
                continue
            if max(xlim,ylim)+1 > local_run_cap(n,b,s,u,v,primes):
                continue
            candidates.append((s,u,v,max_degree))
    return sorted(candidates)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("b", type=int, nargs="+")
    parser.add_argument("--box-limit", type=int, default=175000)
    args = parser.parse_args()
    for b in args.b:
        rows = short_candidates(b,args.box_limit)
        if rows is None:
            print(f"b={b} skipped because the enumeration exceeds the box limit",flush=True)
        else:
            print(f"b={b} candidates={len(rows)}", rows[:5],flush=True)
