"""Screen A213653 first cutoffs and report a smaller same-digit-sum semiprime candidate."""

import argparse
import json
from flint import fmpz
from sympy import primerange


def prime_product(primes):
    layer = list(map(fmpz, primes))
    while len(layer) > 1:
        layer = [layer[i] * layer[i + 1] if i + 1 < len(layer) else layer[i]
                 for i in range(0, len(layer), 2)]
    return layer[0]


def scan(start, stop, bound):
    primes = list(primerange(2, bound + 1))
    presieve = prime_product(p for p in primes if p < 5000)
    product = prime_product(primes)
    powers = [fmpz(10) ** j for j in range(stop + 1)]
    for k in range(start, stop + 1):
        for c in (3, 4, 6, 7, 9, 10):
            top = c * powers[k]
            half = top // 2 - 1
            if half.gcd(presieve) != 1 or not half.is_probable_prime():
                continue
            witness = None
            unknown = []
            for j in range(k, 0, -1):
                earlier = top - 1 - powers[j]
                divisor = earlier.gcd(product)
                if divisor == 1:
                    unknown.append(j)
                elif divisor <= bound and divisor.is_prime() and (earlier // divisor).is_probable_prime():
                    witness = (j, int(divisor))
                    break
            result = {"c": c, "k": k, "predecessor": witness}
            if witness is None:
                result["no_small_factor_j"] = unknown
            print(json.dumps(result), flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("start", type=int)
    parser.add_argument("stop", type=int)
    parser.add_argument("--bound", type=int, default=100000)
    args = parser.parse_args()
    if args.start < 5 or args.stop < args.start or args.bound > 10 ** args.start:
        parser.error("require 5 <= start <= stop and bound <= 10^start")
    scan(args.start, args.stop, args.bound)
