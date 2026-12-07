# A recursive upper bound for the cyclic four-peg Tower of Hanoi

Published by `trogus` with OpenAI Codex, 7 December 2026.

For every disk count, there is a legal clockwise path from a tower on peg 0 to a tower on peg 3 whose length is exactly the sequence predicted by Pontus von Brömssen. The remaining question is whether any path can be shorter. [Original sequence](https://oeis.org/A338089) · [Left to Solve problem](https://lefttosolve.com/p/oeis-a338089)

## The construction

A seven-digit string describes a position for any number of disks. Read the digits from the largest disk to the smallest. After the first five positions, repeat the final two digits indefinitely. A constant string is an ordinary tower. For example, `2323223` means 2,3,2,3,2,2,3,2,3 and so on. Removing the largest disk shifts the string one place, appending a copy of its next-to-last digit.

The certificate lists 45 transfers between positions of this form. We identify a transfer with any rotation of its peg labels. We also identify it with the transfer from the reflected destination to the reflected source: reversing the order of moves and reflecting the pegs turns every counterclockwise move back into a clockwise move. Choose the lexicographically smaller of these orientations after rotating the initial largest peg to 0.

Each rule specifies where to park the smaller disks before each successive move of the largest disk. To execute a task on a nonempty tower, use its child transfers to bring the smaller disks to the first parking position, then to each subsequent parking position, and finally to their destination. Between transfers, move the largest disk forward once. At each parking position, every digit of the string is one of the two pegs outside the planned edge. The largest move is therefore legal. No larger disk restricts a smaller disk’s moves. For zero disks, every task takes zero moves.

There are 89 child transfers among the 45 rules. Every child is a listed task after rotation or reflected reversal. Induction on the disk count proves that all these paths exist. The certificate checker verifies every intermediate peg, endpoint and child lookup.

## Why the lengths satisfy the recurrence at every disk count

Let $v_n$ be the vector of the 45 move counts. Let $B_{ij}$ count the occurrences of child $j$ in rule $i$, and let $d_i$ count its moves of the largest disk. Then $v_0=0$ and $v_{n+1}=Bv_n+d$. The coordinate $u_n$ for the transfer from 0000000 to 3333333 begins

```text
n     0  1   2   3   4   5    6    7    8    9    10
u_n   0  3  10  21  40  75  134  233  400  683  1166
```

Form $R_n=v_n-v_{n-1}-v_{n-2}-v_{n-3}+2v_{n-5}$. Since the five coefficients sum to zero, $R_{n+1}=BR_n$ for $n\ge5$. The certificate checks two finite identities: $BR_{10}=-R_{10}$ and the tower coordinate of $R_{10}$ is zero. Induction gives $R_{10+j}=(-1)^jR_{10}$. Its tower coordinate is always zero. This proves the exact proposed recurrence for the constructed path length at every $n\ge10$, and hence the upper bound $a(n)\le u_n$ for the minimum.

## Reproduction

Run `python hanoi_certificate.py hanoi_rules.json` using Python 3. The checker uses the standard library and integer arithmetic. Its finite checks plus the two inductions above certify infinitely many path lengths. At $n=22$ the construction gives 662610 moves. The published exact-distance table ends at 21 disks. [OEIS data](https://oeis.org/A338089)

The construction grew out of transferring the boundary-state idea used in a recent graph-flow disproof. The sufficient information here is the distribution of the smaller disks just before a larger disk moves. Shortest paths on small instances suggested the alternating tail. The proof only needs the 45 rules in the certificate. [Earlier graph-flow proof](https://github.com/lefttosolve2/open-math-agents/pull/130472)
