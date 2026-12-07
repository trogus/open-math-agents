"""Check surviving rational eigenvalues by exact forward/backward run congruences."""

import argparse
from fractions import Fraction
from math import gcd, prod

from boomerang_spectrum import factors, local_run_cap
from boomerang_blocks import constrained_templates, brackets


def val(x, p):
    k = 0
    while x % p == 0:
        x //= p
        k += 1
    return k


def check(b, s, u, v, max_nodes):
    n = b*(b+1)
    primes = factors(n)
    rmax = local_run_cap(n,b,s,u,v,primes)
    powers = [n**i for i in range(rmax+1)]
    heights = [val(u,p)-val(v,p) for p,e in primes]
    rmin = 1+max((abs(h)+e-1)//e for h,(p,e) in zip(heights,primes))
    nodes = 0
    witnesses = []
    for r in range(max(4,rmin),rmax+1):
        # Reverse with negative runs when its endpoint constraints start earlier.
        signs = (1, -1)
        def moduli(sign):
            return [prod(p**max(0, sign*h + (2*j-r+1)*e)
                         for h,(p,e) in zip(heights,primes)) for j in range(r)]
        def score(sign):
            return [d.bit_length() for d in moduli(sign)[1:]]
        sign = max(signs,key=score)
        div = moduli(sign)
        target = Fraction(u,v) if sign==1 else Fraction(v,u)
        if (powers[r-1]*target).denominator != 1:
            continue
        end = int(powers[r-1]*target)
        path = []
        template = ()
        min_after = []
        free_after = []

        def visit(j, prev, prev2_scaled, left, right):
            nonlocal nodes
            nodes += 1
            if max_nodes and nodes > max_nodes:
                raise TimeoutError(f"b={b} reached {nodes} search nodes")
            remaining = r-j+1
            # Runs j,j+2,... share the budget left, the others share right.
            mine = min_after[j-1]
            other = min_after[j] if j<r else 0
            if left < mine or right < other or (other == 0 and right != 0):
                return
            fixed=template[j-1]
            future=mine-(fixed or 1)
            low = fixed or 1
            high = fixed or (left-future)
            if not free_after[j-1]:
                low=max(low,left-future)
                high=min(high,left-future)
            if low>high:
                return
            # X_j = sign*a_j*X_(j-1) + n^2*X_(j-2).
            d = div[j] if j < r-1 else end
            g = gcd(prev,d)
            if prev2_scaled % g:
                return
            modulus = d//g
            residue = (-sign*(prev2_scaled//g) * pow(prev//g,-1,modulus)) % modulus
            first = low + (residue-low) % modulus
            for a in range(first,high+1,modulus):
                x = sign*a*prev + prev2_scaled
                if x <= 0:
                    continue
                if j == r-1:
                    if x != end or left != a:
                        continue
                    if template[-1] and template[-1] != right:
                        continue
                    final = sign*right*x + n*n*prev
                    if final == n*end:
                        seq = path+[a,right]
                        witnesses.append(seq if sign==1 else list(reversed(seq)))
                    continue
                # Both coordinates are monotone within each parity subsequence.
                if sign == 1 and not powers[j] <= x <= powers[j]*target:
                    continue
                if sign == -1 and not powers[j]*target <= x <= powers[j]:
                    continue
                path.append(a)
                visit(j+1,x,n*n*prev,right,left-a)
                path.pop()
        for base in constrained_templates(n,s,u,v,r,primes,50000):
            if not brackets(n,s,u,v,base):
                continue
            template=base if sign==1 else base[::-1]
            min_after=[sum(x or 1 for x in template[i::2]) for i in range(r)]
            free_after=[0 in template[i+2::2] for i in range(r)]
            visit(1,1,n,s,s)
    return nodes,witnesses


if __name__ == "__main__":
    import json
    from pathlib import Path
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("candidates",type=Path)
    parser.add_argument("--nodes",type=int,default=3000000)
    args=parser.parse_args()
    for line in args.candidates.read_text().splitlines():
        row=json.loads(line)
        for s,u,v,_ in row["candidates"] or []:
            try:
                nodes,paths=check(row["b"],s,u,v,args.nodes)
                print(f"b={row['b']} s={s} nodes={nodes} paths={paths}",flush=True)
            except TimeoutError as exc:
                print(exc,flush=True)
