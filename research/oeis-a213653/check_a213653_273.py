"""Pure-Python certificate for a(273), using decimal prefixes and Lucas primality."""

from math import gcd, prod


def check_prime(p, certificates):
    if p == 2:
        return
    a, factors = certificates[p]
    assert prod(q ** e for q, e in factors) == p - 1
    assert pow(a, p - 1, p) == 1
    for q, e in factors:
        assert 1 < q < p and e > 0
        check_prime(q, certificates)
        assert gcd(pow(a, (p - 1) // q, p) - 1, p) == 1


def below(bound, digit_sum):
    """All numbers below bound, with leading zeros permitted in the fixed width."""
    states = [(0, 0)]
    width = len(str(bound))
    for i in range(width):
        suffix = width - i - 1
        next_states = []
        for prefix, total in states:
            for digit in range(10):
                value = 10 * prefix + digit
                new_sum = total + digit
                if value * 10 ** suffix >= bound:
                    break
                if new_sum <= digit_sum <= new_sum + 9 * suffix:
                    next_states.append((value, new_sum))
        states = next_states
    return [value for value, total in states if total == digit_sum]


def verify(certificates):
    p = 1996633333333333333333333333333
    check_prime(p, certificates)
    minimum = 3 * p
    assert sum(map(int, str(minimum))) == 273
    earlier = below(minimum, 273)
    assert len(earlier) == 63
    for x in earlier:
        assert x % 3 == 0
        q = x // 3
        # Any failing coprime Fermat base proves q composite.
        assert any(gcd(a, q) == 1 and pow(a, q - 1, q) != 1 for a in range(2, 101))
    print(f"a(273) = {minimum} = 3 * {p}. Verified {len(earlier)} earlier candidates.")


if __name__ == "__main__":
    import json
    from pathlib import Path

    filename = Path(__file__).with_name("a213653-273-primes.json")
    verify({int(p): v for p, v in json.loads(filename.read_text()).items()})
