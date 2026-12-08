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

## Lean verification against the catalogue

`HanoiConstruction.lean` imports the catalogue's own definitions of a legal move, reachability and minimum distance. It proves how to lift a path on the smaller disks and how to insert a legal move of their largest neighbor. `HanoiTables.lean` expands the rules into 274 orientations. `HanoiUpper.lean` verifies all 274 rules, the lengths and the integer identities in Lean. The theorem `exists_path` produces the legal path, `actual_le` bounds the catalogue minimum by its length, and `conjectured_path_recurrence` proves the recurrence for that length. The kernel audit of the last two theorems lists only `propext`, `Classical.choice` and `Quot.sound`.

Use Lean 4.33.1, Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474` and the compiled catalogue module `OMAStatements.S_oeis_a338089` on the Lean search path. Its source has Git blob ID `b7f7d0eb61760c55e470f74947c5e76e008f0853`. From this directory, also on the search path, run the following commands in order.

```sh
python hanoi_lean_tables.py
lean -o HanoiConstruction.olean HanoiConstruction.lean
lean -o HanoiTables.olean HanoiTables.lean
lean HanoiUpper.lean
```

## A lower bound for every legal solution

For every $n\ge8$, the minimum satisfies $a(n)\ge15(67/40)^{n-8}$. The proof uses a separate, independently reproducible integer certificate. The Lean files above verify the upper bound.

Number all disks from largest to smallest and let $m_j$ be the number of moves of disk $j$ in any solution. Every $m_j$ is at least three. Project the solution onto any block of nine consecutive disks by erasing all other moves. The remaining moves stay legal because each one originally cleared every smaller disk from its source and destination. Rotate all peg labels to put the largest disk of the block on peg zero. Both the initial and final towers then have the same normalized configuration.

In order from the smallest to largest disk of the block, give moves the integer weights $c=(2,2,-2,-5,-5,-7,-3,-2,-4)$. The file `hanoi_lower9.json` assigns an integer potential to each of the 65,536 normalized configurations. On every legal move from $x$ to $y$ of the disk with weight $c_i$, the verifier checks $\phi(y)-\phi(x)\le c_i$. It checks all 130,816 transitions. Summing along the projected path cancels the potential and gives $\sum_{i=0}^8 c_i m_{j-i}\ge0$ whenever $9\le j\le n$.

Put $q=67/40$, $t_0=c_0$, and $t_i=q t_{i-1}+c_i$. The first eight values are positive and $t_8<0$, as the verifier checks in rational arithmetic. For $j\ge8$ let $L_j=\sum_{i=0}^7 t_i m_{j-i}$. Then

$$L_j-qL_{j-1}=\sum_{i=0}^8 c_i m_{j-i}-t_8m_{j-8}\ge0 \qquad (j\ge9).$$

At $j=8$ we have $L_8\ge3\sum_{i=0}^7t_i$. For all $n\ge8$, $L_n\le(\max_{0\le i\le7}t_i)\sum_{j=1}^n m_j$. Dividing gives the stated bound since $3\sum_{i=0}^7t_i/\max_{0\le i\le7}t_i=8662264842129/570265600000>15$. Run `python hanoi_lower.py hanoi_lower9.json` to check the edge and sign inequalities. The smaller `hanoi_lower.json` uses eight disks and proves growth at least $5/3$ by the same reasoning.

The upper recurrence has characteristic polynomial $(x-1)(x+1)(x^3-x^2-2)$. The positive cubic root $r$ lies between 1.6956 and 1.6957, and the complex pair has modulus $\sqrt{2/r}<r$. Thus the constructed paths cost $O(r^n)$ moves. The lower bound leaves a gap between the proved exponential bases $1.675$ and $r$. Optimality of the constructed paths, the conjectured recurrence for the minimum, and its claimed asymptotic remain open.

The construction also survives three classes of shortcut attempts at every tower size. These include changing the moves of any two disks, at any ranks, while keeping the remaining moves in order. A further Lean theorem shows exactly when other disks can move during a recursive subpath. [Shortcut proofs and verification](hanoi-shortcuts.md)
