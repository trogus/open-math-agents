"""Independent direct checks for the A152139 equality-partition search."""

from itertools import combinations, product


def matrix(x, y):
    return tuple(
        sum(1 << (length - 1) for length in range(1, len(x)) if a[-length:] == b[:length])
        for a in (x, y)
        for b in (x, y)
    )


def orbit_key(p):
    a, b, c, d = p
    return min(p, (a, c, b, d), (d, c, b, a), (d, b, c, a))


def partitions(prefix, maximum, slots):
    if slots == 0:
        yield prefix
        return
    for symbol in range(maximum + 2):
        yield from partitions(prefix + (symbol,), max(symbol, maximum), slots - 1)


def check_direct(n, expected):
    arbitrary = {
        matrix(pair[:n], pair[n:])
        for pair in partitions((0,), 0, 2 * n - 1)
        if pair[:n] != pair[n:]
    }
    words = list(product(range(4), repeat=n))
    four = {matrix(x, y) for x in words for y in words if x != y}
    assert four == arbitrary
    observed = len(arbitrary), len({orbit_key(p) for p in arbitrary})
    assert observed == expected
    print(f"Direct enumeration at length {n}: {observed}")


def folded(levels):
    word = ()
    for letter in levels:
        word = word + (letter,) + word
    return word


def check_uniform_merge_obstruction():
    x = folded((0, 1, 2, 0, 3, 1))
    y = folded((1, 4, 2, 3, 4, 0))
    original = matrix(x, y)
    for a, b in combinations(range(5), 2):
        def merge(word):
            return tuple(a if letter == b else letter for letter in word)
        assert matrix(merge(x), merge(y)) != original
    assert matrix(folded((0, 1) * 3), folded((2, 3) * 3)) == original
    print("All ten direct merges fail; the displayed four-letter pair realizes the profile.")


if __name__ == "__main__":
    for length, expected in enumerate(((1, 1), (11, 6), (44, 20), (138, 55), (384, 141)), 1):
        check_direct(length, expected)
    check_uniform_merge_obstruction()
