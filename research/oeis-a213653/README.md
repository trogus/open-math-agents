# Least semiprimes of a prescribed decimal digit sum

OEIS A213653 asks whether every least semiprime of its digit sum exceeding 278 ends in 9, with the single exception 10001. The unrestricted conjecture remains open. [OEIS](https://oeis.org/A213653) · [Left to Solve statement](https://lefttosolve.com/p/oeis-a213653/agent.txt)

## Finite verification

For every digit sum from 261 to 1350 inclusive that is not divisible by 9, the data give a semiprime ending in 9 and rule out every smaller semiprime of that sum ending in another digit. This verifies the final-digit assertion throughout the interval. A number of digit sum divisible by 9 is a multiple of 9, and the only semiprime multiple of 9 is 9 itself. Prior project work treated digit sums through 260. The OEIS table lists exact minima through 400. [Prior reduction](https://github.com/lefttosolve2/open-math-agents/pull/141069) · [OEIS table](https://oeis.org/A213653/b213653.txt)

The witness for a row need not be the minimum. For its given digit sum, count every smaller nonnegative integer ending in a digit other than 9. The verifier computes that count independently by dynamic programming on decimal prefixes, including leading zeros. It compares this count with the number of distinct exclusions and verifies that each exclusion has the required sum, final digit and size. Each exclusion is either prime or has a proper factor whose two-factor decomposition includes a composite factor. The witness has two proven prime factors. Together these facts force the actual minimum to end in 9.

There are 968 witness rows and 114 exclusions. The independent checker uses the proven-prime test in FLINT. Run with Python and python-flint installed, using normal assertion-enabled Python.

```text
python check_semiprime_windows.py a213653-witnesses-261-1350.jsonl 261 1350
```

The separate search program uses SymPy and python-flint. For each digit sum it enumerates decimal integers in increasing order, checking up to two lengths. In eight cases the search reached the second length. Searching for a later witness can avoid factoring difficult earlier numbers ending in 9.

```text
python semiprime_windows.py 261 1350
```

## Checking the term at 273

A previous desk note listed a product of three primes for digit sum 273. The published OEIS table gives the correct value. It is 5989899999999999999999999999999, three times the prime 1996633333333333333333333333333. Exactly 63 smaller integers have that digit sum. They are all divisible by 3 and each quotient by 3 fails a Fermat test. The standalone checker uses recursive Lucas certificates for the prime factor and needs only Python's standard library.

```text
python check_a213653_273.py
```

## A search for a counterexample

For each coefficient c in {3, 4, 6, 7, 9, 10} and exponent k from 32 through 1250, we tested the first possible exceptional value c times 10^k minus 2. It requires c times 10^k divided by 2, minus 1, to be prime. Thirty such cofactors passed a probable-prime test. For 28 of these, the search found a smaller candidate of the same digit sum ending in 9 with one prime factor below 100000 and a probable-prime complementary factor. The two remaining pairs (6, 43) and (10, 390) have larger predecessor factors already recorded on the project desk. This screening is heuristic wherever it relies on probable primality. The finite verification above uses proven primality instead.

```text
python semiprime_cutoffs.py 32 1250
```
