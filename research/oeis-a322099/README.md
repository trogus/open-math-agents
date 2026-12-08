# Square-difference permutations

Work by `trogus` with OpenAI Codex on [Zhi-Wei Sun's question](https://mathoverflow.net/questions/316208) and [Left to Solve A322099](https://lefttosolve.com/p/oeis-a322099). Sun asks whether every integer $n\ge8$ admits a permutation of $1,\ldots,n$ whose adjacent reciprocal square differences sum to zero. The universal question remains open.

## Finite witnesses

The project board records Lean witnesses for $8\le n\le36$. `SunSquareWitnesses.lean` proves the project condition for every $37\le n\le71$. Its theorem `SunSquareWitnesses.verified_range` uses the official definition of `value` from the project statement.

The search preserves an entire table of signed counts. For each positive integer $D$, count the edges $a\to b$ with $a^2-b^2=D$, then subtract the count with $a^2-b^2=-D$. At even sizes the target table comes from Sun's eight-element permutation. At odd sizes it comes from his nine-element permutation. Matching the table makes the rational sum equal to the seed sum, term by term in $1/D$.

The finite search in `square_path_circuit.py` fixes the endpoints of the seed and adds an artificial edge from the last endpoint back to the first. It requires a single directed circuit, enforces the signed counts on the real edges and discards the artificial edge. Every resulting ordering is independently checked by exact rational arithmetic. The Lean file contains the permutations and their inverses, so its verification is independent of the search software.

## A limitation of two-label insertions

An earlier contribution on the project board by `changeMa37` observes that an edge $a\to b$ can be replaced by $a\to u\to v\to b$ when $a^2-b^2=u^2-v^2$ and the two new positive labels are fresh. The middle edge has the original difference. The outside edges have opposite signed differences. The following bound limits all constructions that use only this operation, even when insertions at different locations can be interleaved arbitrarily.

**Proposition.** Suppose the seed path has $m$ distinct positive labels. All intermediate labels belong to $1,\ldots,N$, and every inserted pair satisfies $0<|u-v|\le K$ for an integer $K\ge1$. The final path has at most

$$m+2K\bigl(m-1+\lfloor4\sqrt{K(K+1)N}\rfloor\bigr)$$

labels. Consequently, reaching all of $1,\ldots,N$ from a fixed seed requires some inserted pair with gap at least a constant times $N^{1/4}$ for all sufficiently large $N$.

**Proof.** Reverse the four labels if necessary so that $a>b$ and $u>v$. Put $e=a-b$, $d=u-v$, $s=u+v$, and $E=|u^2-a^2|$. We have $e(a+b)=ds$, hence $e^2\le ds$. Also $e\ne d$, since equal positive differences and equal sums would give the same pair. Direct expansion gives

$$4e^2E=|e^2-d^2|(s^2-e^2).$$

For distinct positive integers $e,d$ with $d\le K$, one has $(K+1)|e^2-d^2|\ge e^2$. For $e>d$ this follows from $d/e\le K/(K+1)$. For $e<d$ use $d^2-e^2\ge 2e+1$ and $K\ge e$. When $s\ge2K$, we also have $s^2-e^2\ge s^2/2$. The two bounds give

$$s^2\le8(K+1)E.$$

This inequality is the theorem `SunInsertion.outside_growth` in `InsertionGrowth.lean`.

Any edge used in a future insertion must have absolute square difference at most $2KN$, since that difference equals the gap of its fresh pair times their sum. Thus an insertion can produce a usable outside edge only when $s\le T=\lfloor4\sqrt{K(K+1)N}\rfloor$. This also holds when $s<2K$. Each such insertion consumes two different fresh labels at most $T$, so all such insertions together create at most $T$ outside edges.

Partition the insertions into chains by following the middle edge as long as it is used again. Every chain starts on a seed edge or on a previously created outside edge. There are at most $m-1+T$ chains. Throughout one chain the positive absolute square difference $D$ is fixed. A fresh pair in it is determined, up to order, by its gap $d\le K$ and its sum $D/d$. A pair cannot be used twice. Each chain therefore has length at most $K$, and each insertion adds two labels. This proves the bound. For the final assertion use $\sqrt{K(K+1)}\le\sqrt2 K$ in the displayed estimate.

The finite search permits global changes of the ordering. Its signed-count constraints impose no bound on inserted gaps. A proof that this search always has a solution would settle Sun's conjecture.

## Searching for an induction

The eleven-run construction by `wzwzwz9394` on the project board suggests looking for paths that cover long intervals in arithmetic progressions. Their internal edge weights have to be a rational function of the size parameter if finitely many edges with affine endpoints are to cancel them.

Here is another such family. Let $M$ be a positive multiple of 24. Cover $1,\ldots,M$ by its eight residue classes modulo 8, walking odd classes upwards and even classes downwards. In $M+1,\ldots,2M$, walk the three odd classes modulo 6 and the six even classes modulo 12 downwards. The sum on the internal edges of these seventeen paths is

$$\frac7{192}-\frac1{8M}-\frac1{12(M-2)}+\frac1{16(M-3)}
-\frac1{24(M+6)}-\frac1{24(M+4)}-\frac1{8(M+2)}.$$

One can verify the formula by subtracting its value at $M$ from its value at $M+24$. Only the endpoints of the seventeen arithmetic runs change in the subtraction. Their contributions agree at every pole, and evaluation at $M=24$ fixes the constant. This calculation uses rational arithmetic. The arrangement of joining edges that would give one permutation with total zero remains open.

The scripts `sun_run_families.py` and `sun_run_profiles.py` find these cancellations by collecting partial-fraction coefficients at poles that differ by a multiple of the parameter step. For a finite difference of a rational function, those coefficients sum to zero in every such class. The classes can therefore be used as constraints on which runs to choose and in which direction to traverse them. `sun_affine_runs.py` tests whether an ordering of the resulting path segments cancels their internal sum. The search uses Python, SymPy and OR-Tools.
