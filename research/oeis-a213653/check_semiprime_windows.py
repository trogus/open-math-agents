"""Verify witness rows independently by decimal prefix counting and primality proofs."""

import json
import sys
from functools import cache
from pathlib import Path

from flint import fmpz


@cache
def completions(positions, total):
    """Width-positions strings of a specified digit sum whose last digit is not 9."""
    if total < 0 or total >= 9 * positions:
        return 0
    if positions == 1:
        return 1
    return sum(completions(positions - 1, total - d) for d in range(10))


def count_below(bound, total):
    digits = list(map(int, str(bound)))
    result = 0
    for i, digit in enumerate(digits):
        left = len(digits) - i - 1
        for d in range(digit):
            if left:
                result += completions(left, total - d)
            else:
                result += int(d == total and d != 9)
        total -= digit
    return result


def verify(rows, lower, upper):
    assert sorted(row["n"] for row in rows) == [n for n in range(lower, upper + 1) if n % 9]
    for row in rows:
        n, w, p = row["n"], int(row["witness"]), int(row["p"])
        assert sum(map(int, str(w))) == n and w % 10 == 9
        assert w % p == 0 and fmpz(p).is_prime() and fmpz(w // p).is_prime()
        excluded = {int(x): int(f) for x, f in row["excluded"]}
        assert count_below(w, n) == len(excluded)
        for x, f in excluded.items():
            assert 0 < x < w and x % 10 != 9 and sum(map(int, str(x))) == n
            if f == 1:
                assert fmpz(x).is_prime()
            else:
                assert 1 < f < x and x % f == 0
                assert not fmpz(f).is_prime() or not fmpz(x // f).is_prime()
    print(f"Verified all {len(rows)} digit sums with n % 9 != 0 in [{lower}, {upper}].")


if __name__ == "__main__":
    rows = [json.loads(line) for line in Path(sys.argv[1]).read_text().splitlines()]
    verify(rows, int(sys.argv[2]), int(sys.argv[3]))
