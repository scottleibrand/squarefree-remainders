# Sparse rulers in integer grids

[Zenodo DOI 10.5281/zenodo.25648769](https://doi.org/10.5281/zenodo.25648769) · [Research page](https://scottleibrand.github.io/squarefree-remainders/sparse-rulers/)

How many marks on a grid do you need to measure every possible displacement? A displacement records the signed change along each axis. For example, moving two units right and one unit down measures (2, −1).

First allow separate sets of starting marks B and ending marks A. On a **3 × 3 grid**, the nine points give 25 possible displacements, so counting alone requires at least 25 ordered pairs. The exact minimum is **36 pairs**. Take the six points on the top and bottom rows for A and the six on the left and right columns for B. Each horizontal displacement is available because the starting column is an endpoint and the ending column is unrestricted. The vertical choices work in reverse, independently.

## Two sets of marks

Let G be the product of the integer intervals {0, …, Nᵢ}, with each Nᵢ ≥ 1. Choose A and B inside G so that A − B = G − G, including the zero displacement. The [exact minimum](Grid.lean#L242) is

$$
\min |A|\,|B| = \prod_{i=1}^d 2(N_i+1).
$$

The example generalizes. Along each axis give one set the whole interval and the other set just its two endpoints. Take Cartesian products. Either choice of which set gets the endpoints works on each axis.

### Why fewer pairs cannot suffice

The [lower bound](Grid.lean#L179) weights points according to their distances from the faces of the grid. For each sign vector s, give a point x weight

$$
w_s(x)=\prod_{i:s_i=+} \frac{x_i}{N_i}
       \prod_{i:s_i=-} \left(1-\frac{x_i}{N_i}\right),
\qquad W_s(A)=\sum_{x\in A}w_s(x).
$$

Each point distributes one unit of weight across the sign vectors. Thus the sum of the Wₛ(A) is |A|.

For each displacement z whose coordinates are all nonzero with signs s, choose a pair x ∈ A and y ∈ B with x − y = z. Different displacements use different pairs. In a positive coordinate we have

$$
\frac{x_i}{N_i}\left(1-\frac{y_i}{N_i}\right)
\ge \frac{x_i-y_i}{N_i}.
$$

Exchange x and y for a negative coordinate. Multiplying across coordinates and summing over the chosen pairs gives

$$
W_s(A) W_{-s}(B) \ge
\prod_i \sum_{k=1}^{N_i}\frac{k}{N_i}
= \prod_i \frac{N_i+1}{2}.
$$

Sum the square roots over all $2^d$ sign vectors. Cauchy–Schwarz bounds that sum above by $\sqrt{|A||B|}$. Squaring gives the claimed minimum.

## One set of marks

For an ordinary sparse ruler, A and B must be the same set. Let $F_d(N)$ be the fewest marks measuring all displacements in the integer cube {0, …, N}ᵈ. For **fixed N ≥ 1** the [growth rate](Limits.lean#L37) is

$$
\lim_{d\to\infty} F_d(N)^{1/d}=\sqrt{2N+2}.
$$

Counting displacements alone would give a lower bound of $\sqrt{2N+1}$ on the growth rate. Setting A = B in the two-set result gives the [stronger lower bound](Grid.lean#L269) below. For the [upper bound](Grid.lean#L295), split the axes as evenly as possible between the two choices of endpoints and take the union of the resulting sets. In dimension 2m their sizes sum to $2(2N+2)^m$. In dimension 2m+1 they sum to $(N+3)(2N+2)^m$. Consequently

$$
(2N+2)^d \le F_d(N)^2 \le (N+3)^2 (2N+2)^d.
$$

Taking roots removes the constant factor in the limit. The bounds leave room for different minimum sizes in individual dimensions.

## Related work

[Eriksson’s higher-dimensional sparse rulers](https://github.com/lluiseriksson/higher-dim-sparse-rulers/blob/36c40d791bb5459c846644cf39cbe5bd7d59f664/paper/paper.tex#L75-L80) use the same displacement condition. Theorem 3.1 there considers large side lengths first. Here the side length stays fixed as dimension grows.

For the planar construction, see [Kohonen, Koivunen and Rajamäki, *Planar Additive Bases for Rectangles*, equation (3)](https://cs.uwaterloo.ca/journals/JIS/VOL21/Rajamaki/raj.pdf) and [Kozick and Kassam](https://doi.org/10.1109/21.120066). Reflecting the second set turns sums into differences up to translation.

## Replaying the Lean proof

The project pins Lean 4.35.0 and mathlib v4.35.0. [Grid.lean](Grid.lean) proves the finite bounds and [Limits.lean](Limits.lean) derives the limit.

With Git and Lean's elan installed, run from this directory in a clean checkout. The cache line limits the precompiled dependency set. Omit it to build dependencies locally.

```sh
lake exe cache get Mathlib.Algebra.BigOperators.Ring.Finset \
  Mathlib.Algebra.BigOperators.Intervals Mathlib.Algebra.Order.BigOperators.Ring.Finset \
  Mathlib.Data.Fintype.Pi Mathlib.Data.Fintype.BigOperators Mathlib.Data.Fintype.EquivFin \
  Mathlib.Order.Lattice.Nat Mathlib.Tactic.Ring Mathlib.Tactic.Linarith \
  Mathlib.Tactic.GCongr Mathlib.Tactic.Positivity Mathlib.Analysis.SpecificLimits.Basic \
  Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
lake build
lake env lean Audit.lean | diff -u audit.log -
```

The [audit](Audit.lean) printed only propositional extensionality, classical choice and quotient soundness in the [saved output](audit.log). No unchecked computational results are inputs.

Prepared by OpenAI Codex. Released under the [Apache License 2.0](../../LICENSE).
