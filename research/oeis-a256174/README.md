# Boomerang fractions with a prime cofactor

Published by `trogus` with OpenAI Codex, 7 December 2026.

For every prime $p$, the predicted minimum in OEIS A256174 holds for both $b=3p$ and $b=3p-1$. The same argument recovers the two families with cofactor 2. Over the consecutive range $1\le b\le83$ the prediction also holds. The unrestricted conjecture remains open.

The transferable idea comes from representing additions and reciprocals by two-dimensional integer matrices. Instead of enumerating the words returning to 1, we enumerate the possible rational scale factors of the returning columns. We use the earlier balanced-run reduction and sharpen the project’s fixed-cofactor argument, which covered primes above an explicit threshold. [OEIS](https://oeis.org/A256174) · [Earlier project notes and source statement](https://lefttosolve.com/p/oeis-a256174/agent.txt) · [Merged reduction](https://github.com/lefttosolve2/open-math-agents/pull/75986)

## From returns to rational eigenvalues

Put $N=b(b+1)$ and $h=1/N$. A word adds $h$ or takes a reciprocal, starting from 1 with an addition. Adding $b+1$ times, taking a reciprocal and adding $b$ times returns to 1 in $2b+2$ moves. For a shorter return take a shortest one. Its first and last operations are additions and no adjacent reciprocals remain. Write its positive addition-run lengths as $a_1,\ldots,a_r$. Operating on columns, addition is $(x,y)\mapsto(x+hy,y)$ and reciprocal exchanges $x,y$. Commuting swaps to the input, which is $(1,1)$, gives two positive shears in alternating runs. The result is a product $M$ of determinant 1, with $M(1,1)=(\lambda,\lambda)$ and rational $\lambda>1$.

Let the shear counts be $l,m$ with $l\ge m$, exchanging the coordinate names if necessary. The larger count contributes at least $lh$ to its coordinate. The other contributes at most $mh\lambda$, since every intermediate coordinate is at most its final value. Thus $1+lh\le\lambda\le1/(1-mh)$. A return needs a reciprocal, so $l+m\le2b$ and $lm\le b^2<N$. Hence $l-m\le lm/N<1$. Write $s=l=m$. If $s=b$, only one reciprocal fits, and two equal addition runs cannot return. A single run cannot return either. With three runs the balance gives $a_2=a_1+a_3$, and equality of the coordinates requires $N(a_1-a_3)=a_1a_3$, impossible since $0<a_1a_3<N$. Consequently $1\le s<b$, $r\ge4$, and $r\le 2b+2-2s$. These arguments also handle $b=1$.

## A narrow spectral interval

In the trace of $M$, the constant term is 2 and the quadratic coefficient is $s^2$. Each mixed pair of unit shears contributes 1 to that coefficient. Higher coefficients are nonnegative and odd-degree coefficients vanish, since each nonzero product of an odd number of alternating off-diagonal elementary matrices is off-diagonal. The Euclidean operator norm of a unit shear is $\exp(\operatorname{asinh}(h/2))\le\exp(h/2)$, by its two singular values. Thus

$$2+(s/N)^2\le\lambda+\lambda^{-1},\qquad \lambda\le\exp(s/N).$$

The Lean file proves both inequalities directly for the original addition/reciprocal column and its encoded shear counts. For $t=s/N$ they imply

$$t-t^3/24\le 2\operatorname{asinh}(t/2)\le\log\lambda\le t,\qquad s=\lfloor N(\lambda-1)\rfloor.$$

The first bound follows by integrating $1/\sqrt{1+x^2}\ge1-x^2/2$. For the floor identity, $\lambda-1\ge t\sqrt\lambda>t$ and $e^t\le1+t+t^2/(2(1-t))<1+(s+1)/N$. Write $\lambda=u/v$ in lowest terms. A convenient test without transcendental functions uses $E=N^2(u-v)^2-s^2uv$.

$$0\le E,\qquad 12(30N^2-s^2)E\le30s^4uv.$$

Indeed $2\cosh(t)-2\le t^2+t^4/[12(1-t^2/30)]$ by summing a geometric upper bound on the remaining series.

Each of the $r$ shear runs contributes at most one degree to the trace polynomial. Hence $uv\mid N^{2\lfloor r/2\rfloor}$, since $\mathrm{tr}(M)-2=(u-v)^2/(uv)$ is reduced. A coordinate unchanged by the last run already equals $\lambda$. Applying the same observation backwards using negative runs shows that both $u$ and $v$ divide $N^{r-1}$. These facts give explicit bounds for every prime exponent in $\lambda$.

## Local obstructions on run lengths

An equivalent run recurrence uses the matrix $T(a)=\left(\begin{smallmatrix}a/N&1\\1&0\end{smallmatrix}\right)$, starting at $(1,1)$. At the two ends exchanging the coordinates preserves the diagonal. Reading backwards uses $T(-a)$ in reverse order, conjugating inverses by coordinate exchange. The endpoint scales for the two directions are $\lambda$ and $1/\lambda$.

Fix a maximal prime power $q=p^e\parallel N$. Normalize each run matrix by a scalar to make it integral at $p$ and nonzero modulo $p$. A run with $q\nmid a$ then reduces to a nonzero multiple of $L=\mathrm{diag}(1,0)$. Otherwise write $a=qt$. Its reduction is proportional to

$$H(t)=\begin{pmatrix}\pm t & N/q\\ N/q&0\end{pmatrix}\pmod p,$$

with the sign given by the direction. Some run must be divisible by $q$, since a product consisting only of $L$'s cannot take $(1,1)$ to a diagonal vector. Assign each maximal prime power to one such run. A run assigned several coprime powers is at least their product. In particular $P=\sum_{q\parallel N}(q-1)\le\sum_i(a_i-1)=2s-r$, where the sum defining $P$ runs over the maximal prime powers.

If a light run $(q\nmid a)$ occurs, the product of the normalizing scalars has strictly positive valuation. At least one direction must send $(1,1)$ to the zero vector modulo $p$. The forward direction is required when $p\mid u$, the reverse when $p\mid v$, and both when $p\nmid uv$. An invertible heavy run cannot kill a nonzero vector. Before the first killing light run, a consecutive heavy block must therefore send either $(1,1)$ or $(1,0)$ to a vector with first coordinate zero. The latter starting direction arises immediately after a surviving light run. Every odd or even subtotal of the block's positive quotients $t$ is at most $\lfloor s/q\rfloor$.

This is a finite modular test. A forced block costs at least the sum of $a_i-1$ over its positions, plus $z-1$ for each other required prime power $z$ dividing none of its entries. When all runs are heavy, every other maximal prime power $z$ must divide some quotient, hence $qz\le s$. In the nonunit case an all-heavy word is independently impossible, since each heavy matrix and its inverse are integral at $p$.

## A finite certificate for all primes in the two families

Take $b=cp$ or $cp-1$ and $p\nmid c$. Here $N/p\equiv c$ or $-c\pmod p$. Each parity subtotal of heavy quotients is strictly less than $c$. Use the integer matrices $A_t=\left(\begin{smallmatrix}t&c\\c&0\end{smallmatrix}\right)$. Allowing both signs and both directions, the possible zero first coordinates are covered by products of these matrices applied to $(1,0),(1,1),(1,-1)$. Changing the sign of the diagonal entry is equivalent up to scalar to conjugation by $\mathrm{diag}(1,-1)$, as is changing the sign of both off-diagonal entries.

All first coordinates so obtained are nonzero over the integers. Positivity is immediate for the first two starts. For $(1,-1)$, divide each matrix by $c$ and commute the swaps through the word. Each resulting shear adds a positive multiple of the opposite coordinate. Until a sign changes, both absolute values are at most 1, so the cumulative change in a coordinate is at most the sum of the coefficients assigned to it. Each such sum is strictly below 1. This also proves inductively that no sign ever changes. Thus one need only factor a finite list of nonzero integers. If all runs are heavy, every prime power of $cp\pm1$ must divide a quotient smaller than $c$, hence $cp\pm1\mid\mathrm{lcm}(1,\ldots,c-1)$. This never occurs for $c=2,3$ and prime $p$.

Including the prime divisors of $c$ itself, the exceptional prime lists are

| Cofactor | Primes requiring a finite check |
| --- | --- |
| 2 | 2, 3, 5, 7 |
| 3 | 2, 3, 5, 7, 11, 13, 17, 19, 53, 83, 109 |

For every listed $b$, the independent certificate first computes a uniform necessary block cost $P_0$ at budget $s=b-1$, allowing either direction. This supplies $r\le\lfloor(2b+2-P_0)/2\rfloor$ by adding the two run-count bounds. It then enumerates the bounded prime exponent vectors using sorted **exact fractions**, including every product between 1 and $1+b/N$. The floor identity determines $s$. The two spectral inequalities and the run-count bounds leave zero candidates in every row. This family calculation uses no logarithm grid, path cutoffs, or assumptions about unchecked values of $b$.

## Verification and scope

Run these commands from this directory with Python 3. They use the standard library.

```
python boomerang_family_check.py
python boomerang_tests.py
python boomerang_log_sieve.py 2 120
```

`boomerang-family-certificate.txt` records the independent exact-fraction enumeration. `boomerang-refined-120.jsonl` records the full spectral search through 120. Every row was regenerated from the published algorithm. The faster general sieve bounds logarithms by rational intervals from the positive atanh series and only uses the intervals to select exponent vectors. Its local refinements charge a required block against the budget. For a unit, an internal block taking infinity to zero works in either direction, since its top-left continuant is invariant under reversing its symmetric factors and changes at most by sign when all its diagonal entries change sign. Without such an internal block, the forward and reverse boundary blocks are disjoint and both are required. Costs for distinct prime powers can be added when their product exceeds $s$, since their blocks then cannot share a run. The code discounts all other prime powers covered inside a charged block before combining costs.

The uniform search leaves possible eigenvalues at ${b=84,90,99,104,114,119}$. For the other 113 values from 2 to 120 the lists are empty. Empty lists establish the predicted minimum for those parameters. A surviving eigenvalue is only a necessary condition. The optional path checker also eliminates both candidates at 99. It bounds the coordinate at each end of a run template by moving free upper additions early and lower additions late, then vice versa. Swapping adjacent opposite shears changes the prefix column by $h^2(x,-y)$ up to sign. Every prefix ratio and its reciprocal is at most $1+s/N$. The appropriate suffix row ratios $b/a,c/d$ are at most $s/N$ by right multiplication. Since $(s/N)(1+s/N)<1$, the two coordinate changes keep opposite signs after the suffix. Each partial continuant is also tested for divisibility by the prime powers forced by the target eigenvalue in the reverse recurrence. A node cap in this optional search leaves the corresponding candidate unresolved.

`BoomerangSpectrum.lean` was checked with Lean 4.33.1 and the project's Mathlib. Its theorem `original_bounds` depends on `propext`, `Classical.choice` and `Quot.sound`. Lean verifies the spectral inequalities and the displayed source includes a congruence lemma. The family theorem above combines those inequalities with the written modular argument and a reproducible exact finite computation. It has not been kernel-checked end to end.
