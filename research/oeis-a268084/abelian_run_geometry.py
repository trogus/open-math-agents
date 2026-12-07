"""Exact counts of binary abelian-square types from run lengths, independent of total length."""

from collections import defaultdict
from itertools import combinations_with_replacement, groupby, product
from random import Random


def segments(runs):
    """Doubled coordinates of the closed horizontal/vertical half-vector segments."""
    x = y = 0
    boxes = []
    for i, length in enumerate(runs):
        assert length > 0
        nx, ny = (x + length, y) if i % 2 == 0 else (x, y + length)
        boxes.append(((x, nx), (y, ny)))
        x, y = nx, ny
    result = set()
    for a, b, c in combinations_with_replacement(boxes, 3):
        rect = []
        for (al, ah), (bl, bh), (cl, ch) in zip(a, b, c):
            lo = max(0, 2 * (bl - ah), 2 * (cl - bh), cl - ah)
            hi = min(2 * (bh - al), 2 * (ch - bl), ch - al)
            if lo > hi:
                break
            rect.append((lo, hi))
        if len(rect) == 2:
            (xl, xh), (yl, yh) = rect
            assert xl == xh or yl == yh
            result.add((xl, xh, yl, yh))
    return result


def merged(lines):
    result = []
    for fixed, intervals in lines.items():
        left, right = -2, -2
        for a, b in sorted(intervals):
            if a > right + 1:
                if right >= 0:
                    result.append((fixed, left, right))
                left, right = a, b
            else:
                right = max(right, b)
        result.append((fixed, left, right))
    return result


def count(shapes, t):
    horizontal, vertical = defaultdict(list), defaultdict(list)
    for x0, x1, y0, y1 in shapes:
        xl, xh = (t*x0+1)//2, t*x1//2
        yl, yh = (t*y0+1)//2, t*y1//2
        if xl <= xh and yl <= yh:
            if yl == yh:
                horizontal[yl].append((xl, xh))
            else:
                assert xl == xh
                vertical[xl].append((yl, yh))
    h, v = merged(horizontal), merged(vertical)
    intersections = sum(xl <= x <= xh and yl <= y <= yh
                        for y, xl, xh in h for x, yl, yh in v)
    return sum(b-a+1 for _, a, b in h+v) - intersections - 1


def direct(bits):
    prefix = [0]
    for bit in bits:
        prefix.append(prefix[-1] + bit)
    return len({(k, prefix[i+k]-prefix[i])
                for k in range(1, len(bits)//2+1) for i in range(len(bits)-2*k+1)
                if prefix[i]+prefix[i+2*k] == 2*prefix[i+k]})


def test_small(maximum):
    words = checks = 0
    for n in range(1, maximum+1):
        for tail in product(range(2), repeat=n-1):
            root = (0,) + tail
            runs = [len(list(g)) for _, g in groupby(root)]
            shapes = segments(runs)
            values = {}
            for t in range(1, 9):
                value = count(shapes, t)
                assert value == direct([bit for bit in root for _ in range(t)]), (root, t)
                if t >= 5:
                    assert value == 2*values[t-2]-values[t-4], (root, t)
                values[t] = value
                checks += 1
            words += 1
    print(f"Compared {checks} counts for {words} roots against direct substring enumeration.")


def search(samples):
    rng = Random(268084)
    max_length = 0
    best = None
    for i in range(samples):
        r = rng.randrange(2, 19)
        big = rng.randrange(50, 2000000)
        if i % 4 == 0:
            runs = [rng.choice((1, 2, 3, big)) for _ in range(r)]
        elif i % 4 == 1:
            runs = [rng.randrange(1, big+1) for _ in range(r)]
        elif i % 4 == 2:
            runs = [rng.choice((1, 2, 3, 1 << rng.randrange(1,22))) for _ in range(r)]
        else:
            runs = [max(1, (big if j % 2 == 0 else 1) + rng.randrange(-3,4)) for j in range(r)]
        shapes = segments(runs)
        n = sum(runs)
        a, b, c, d = (count(shapes, t) for t in range(1,5))
        if a < n//4 or b < n//2 or 2*(c-a) < n or 2*(d-b) < n:
            raise RuntimeError(f"Candidate base {runs} with counts {(a,b,c,d)}")
        max_length = max(max_length,n)
        if n > 100 and (best is None or a/n < best[0]):
            best = (a/n, a, n, runs)
    print(f"Checked {samples} additional bases and their dilations; largest base length {max_length}.")
    print(f"Smallest observed ratio for a base longer than 100: {best}")


if __name__ == "__main__":
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--small", type=int, default=9)
    parser.add_argument("--samples", type=int, default=5000)
    args = parser.parse_args()
    test_small(args.small)
    search(args.samples)
