"""Certify the last digit of a minimum without factoring earlier numbers ending in 9."""

import argparse
import json
from itertools import chain

from semiprime_cutoffs import fmpz, prime_product, primerange


def digit_words(length, total, prefix=0):
    """Increasing decimal integers of the prescribed length and digit sum."""
    if length == 0:
        yield prefix
        return
    low = max(total - 9 * (length - 1), int(prefix == 0))
    for digit in range(low, min(9, total) + 1):
        yield from digit_words(length - 1, total - digit, 10 * prefix + digit)


def is_semiprime(value, primes, product, thorough):
    x = fmpz(value)
    common = x.gcd(product)
    if common > 1:
        p = next(p for p in primes if common % p == 0)
        q = x // p
        if q.is_probable_prime() and q.is_prime():
            return True, p
        return False, p
    if not thorough:
        return None, None
    if x.is_probable_prime() and x.is_prime():
        return False, 1
    factors = x.factor_smooth(bits=22, proved=0)
    for f, multiplicity in factors:
        if 1 < f < x:
            q = x // f
            if not (f.is_probable_prime() and q.is_probable_prime()):
                return False, int(f)
            if f.is_prime() and q.is_prime():
                return True, int(f)
    return None, None


def solve_window(n, primes, product, limit):
    digits = (n + 8) // 9
    earlier_good = []
    exclusions = []
    windows = (digit_words(length, n) for length in (digits, digits + 1))
    for rank, x in enumerate(chain.from_iterable(windows), 1):
        if rank > limit:
            break
        last = x % 10
        status, factor = is_semiprime(x, primes, product, thorough=last != 9)
        if last == 9 and status is True:
            return dict(n=n, witness=str(x), p=str(factor), rank=rank, excluded=exclusions)
        if last == 9:
            if status is None:
                earlier_good.append(x)
            continue
        if status is False:
            exclusions.append([str(x), str(factor)])
            continue
        unresolved = []
        for y in earlier_good:
            other, div = is_semiprime(y, primes, product, thorough=True)
            if other is True:
                return dict(n=n, witness=str(y), p=str(div), rank=rank,
                            excluded=[r for r in exclusions if int(r[0]) < y])
            if other is None:
                unresolved.append(str(y))
        return dict(n=n, candidate=str(x), semiprime=status, p=str(factor),
                    unresolved_earlier=unresolved, rank=rank)
    return dict(n=n, exhausted=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("start", type=int)
    parser.add_argument("stop", type=int)
    parser.add_argument("--limit", type=int, default=10000)
    args = parser.parse_args()
    primes = list(primerange(2, 10001))
    product = prime_product(primes)
    for n in range(args.start, args.stop + 1):
        if n % 9:
            print(json.dumps(solve_window(n, primes, product, args.limit)), flush=True)
