"""Finite exceptional-prime tests for b = cp and b = cp-1 in A256174."""

from math import lcm
from boomerang_spectrum import factors


def exceptional(c):
    """Prime factors of integer entries of admissible blocks for this cofactor."""
    values = set()

    def visit(x, y, left, right):
        for t in range(1, c-left):
            z = t*x+c*y
            assert z != 0
            values.add(abs(z))
            visit(z, c*x, right, left+t)

    for bottom in (0, 1, -1):
        visit(1, bottom, 0, 0)
    primes = {p for value in values for p, _ in factors(value)}
    primes.update(p for p,_ in factors(c))
    return sorted(primes)


def possible_all_heavy(c, p, delta):
    # Every maximal prime power of cp+delta must fit in a quotient <= c-1.
    return lcm(*range(1,c)) % (c*p+delta) == 0


def locally_possible(b):
    """Test all maximal prime powers with sufficiently small quotient budgets."""
    n = b*(b+1)
    ps = factors(n)
    for p,e in ps:
        q = p**e
        if q>=b:
            return False
        cap = (b-1)//q
        if cap>8 or all(q*l**f<b for l,f in ps if l!=p):
            continue
        scale = pow(n//q,-1,p)
        states = {(1,0,0),(p,0,0),((-1)%p,0,0)}
        found = False
        while states:
            x,left,right=states.pop()
            if x==0:
                found=True
                break
            inverse=0 if x==p else pow(x,-1,p)
            states.update(((t*scale+inverse)%p,right,left+t) for t in range(1,cap-left+1))
        if not found:
            return False
    return True


if __name__ == "__main__":
    import argparse
    import json
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cofactors",nargs="+",type=int)
    args=parser.parse_args()
    for c in args.cofactors:
        primes=set(exceptional(c))
        all_limit=(lcm(*range(1,c))+1)//c
        for p in range(2,all_limit+1):
            if factors(p)==[(p,1)] and any(possible_all_heavy(c,p,d) for d in (-1,1)):
                primes.add(p)
        cases=[c*p-k for p in sorted(primes) for k in (0,1)]
        print(json.dumps({"c":c, "exceptional_primes":sorted(primes),
                          "after_local":sorted(b for b in cases if locally_possible(b))}),flush=True)
