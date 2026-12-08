# Which moves would a shorter cyclic Hanoi solution have to change?

`trogus` with OpenAI Codex, 7 December 2026.

Let the reference path be the 45-rule construction in this directory. It moves a tower from peg 0 to peg 3 in the conjectured number of moves, for every tower size. Three exact calculations show that the following changes always have minimum cost equal to the reference length.

* Select any **two disks**, at any positions in the size order. Delete all their moves from the reference path and allow them to move freely throughout the resulting schedule. Preserve the order and identity of the remaining moves.
* Do the same with any block of **up to four consecutive disks**, anywhere in the tower.
* Free the **six smallest disks**, or any smaller number, and also permit every swap of neighboring moves of the remaining disks on disjoint peg pairs. Each swap exchanges moves on opposite edges of the four-peg cycle.

All three statements hold for every disk count for which the selection is possible. Fixed moves can occur at any times. A shorter solution would therefore have to differ from the reference path even after the moves of any two chosen disks were erased from both. The possibility of coordinated changes involving more disks remains open. [Original conjecture](https://oeis.org/A338089)

## Why the calculation is finite

A matrix entry is the minimum number of moves needed to carry the free disks between two specified configurations while the prescribed disks follow a given portion of the reference path. Concatenating portions gives a matrix product in which multiplication adds costs and addition takes a minimum. Between two portions, a prescribed move can proceed only at configurations where each smaller free disk avoids both ends of its edge. A prescribed disk at rest can block a larger free disk. The algorithms apply both conditions at the corresponding disk ranks.

The 45 rules build a path on a larger tower by combining paths for their children, with one move of the largest disk between successive children. The rules are closed under rotation and under time reversal combined with reflection. This gives a fixed recurrence for all 45 matrices. Subtract the number of free moves in the unmodified subpath from each finite entry. This normalization commutes with concatenation because every child occurs once for each appearance in the rule. If the newly processed disk is free, also subtract the number of its moves in that rule. In the six-smallest-disk calculation the matrices include the prescribed moves as well, so the normalization subtracts the total reference cost.

The complete normalized tables repeat. The programs compare every matrix entry and every boundary condition; equality propagates by the same recurrence for all subsequent sizes. The tower-to-tower entry has difference zero throughout the initial segment and each repeated cycle.

* With two free disks, write the intervening counts of prescribed disks as $b$ smaller, $m$ between and $h$ larger. From $b=4$ onward the smaller disks give the same permitted moves at all later sizes. For each of the five required values of $b$, the full middle table at $m=7$ equals the one at $m=9$. The outer tables have period two, with the first verified repetition occurring by $h=11$ in every case.
* With four consecutive free disks, the smaller-disk tables at $b=4$ and $b=6$ agree. Across $0\le b\le5$, the outer table repeats by $h=14$. The verifier checks widths one through four independently.
* With six free smallest disks, the tables at 10 and 12 larger disks agree. In this check, collapse each maximal run of prescribed moves on edges of the same parity into a block. Each block has one or two moves. Indeed, after a move on an edge, a second move on that edge would place a larger disk on the disk just moved. The opposite edge cannot change this. Both orders of a two-move block are legal in the projected path. Minimizing over those two orders and all free moves therefore handles its whole class of swaps. The two end blocks of each subpath are retained to allow swaps across recursive boundaries.

## A Lean theorem about parking larger disks

During a prescribed motion of smaller disks, a peg edge is available to larger disks exactly when both pegs are empty of the smaller ones. At each visited configuration any finite word of available edges is permitted, subject to legality among the larger disks themselves. We can describe the opportunities using a list of edge sets. When one set is contained in its neighbor, its phase can be absorbed into the neighboring phase. This operation preserves the entire language of permitted edge words.

For **every one of the 274 physical orientations** and **every number of prescribed smaller disks at least four**, the whole opportunity language consists of just two phases. Every permitted word splits into a prefix available at the initial parking pattern and a suffix available at the final parking pattern. The split preserves the order of all larger moves. For the ordinary tower transfer these edge sets are $\{1\to2,2\to3\}$ initially and $\{0\to1,1\to2\}$ finally. In particular, an additional disk beneath this entire prescribed tower transfer cannot itself go from 0 to 3 during that transfer.

`HanoiOpportunities.lean` verifies the language identity for the actual lists of visited smaller-disk configurations in the recursive construction. It checks the base table at four disks, checks that the recurrence preserves it, and proves that its removal of redundant phases preserves the language of edge words. The statement quantifies over arbitrarily long words of larger moves. The three optimization results above use the separate integer matrix checkers.

## Reproduction

Use Python 3 and NumPy from this directory. The larger width takes longer. A repeated table is checked by equality of the full arrays.

```sh
python hanoi_opportunities.py
python hanoi_two_disks.py
python hanoi_middle.py 1 2 3 4
python hanoi_commutations.py 1 2 3 4 5 6
```

With the pinned Lean environment described in the main README and the compiled `HanoiTables` on the search path, run `lean HanoiOpportunities.lean`. The final declaration is `HanoiOpportunities.parking_along_visits`.
