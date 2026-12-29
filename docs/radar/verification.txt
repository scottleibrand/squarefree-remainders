# How many transmitter selections preserve every virtual position?

[Zenodo DOI 10.5281/zenodo.25648282](https://doi.org/10.5281/zenodo.25648282) · [Research page](https://scottleibrand.github.io/squarefree-remainders/radar/)

Consider an array with fixed transmitters and receivers. A transmitter at $x$ and a receiver at $y$ provide a virtual position $x+y$. Can we convey information by choosing which transmitters to activate, while preserving **every** virtual position? Two results below concern the optimization in [Rajamäki and Pal, Asilomar 2024, equation (5) and section 4](https://arxiv.org/pdf/2412.21002#page=3). The first gives an exact maximum for a family of parameters. The second exhibits a case where receiver gaps change the number of bits available from one selection.

[Lean statements](Results.lean) · [Proof checks](replay.txt) · [Replay instructions](#verification)

## Model

Let $P,R$ be finite sets of nonnegative integer positions, with $n$ transmitters and $r$ receivers. Normalize both minima to zero. Require $P+R=\{0,\ldots,M-1\}$. A word is a subset $S\subseteq P$ of a specified size with $S+R=P+R$. A codebook with $C$ words can encode $b$ fixed bits per choice when $C\ge 2^b$. Both physical layouts stay fixed across words.

## Four active transmitters

Suppose $n\ge4$, $n+r-1\le M$ and $3r<M\le4r$. Three active transmitters cannot cover $M$ positions. With four active, define $D=4r+1-M$ and $h=\min(n-2,2D)$. The maximum number of words over all layouts is

$$
\left\lfloor\frac{h^2}{4}\right\rfloor-\binom{\max(0,h-D)}{2}.
$$

Consecutive receivers always attain this maximum. For example, with ten transmitters and eight receivers covering 27 virtual positions, the formula gives **15**. That is one word short of four fixed bits. The witness uses transmitters at 0, 5, 6, 7, 8, 11, 12, 13, 14 and 19.

### Proof guide

1. The extreme virtual positions force the two extreme transmitters. Each word therefore corresponds to an edge between the two selected interior transmitters. [Selection.lean](Selection.lean) proves the endpoint reduction for arbitrary finite layouts, and [Four.lean](Four.lean) proves the edge correspondence.
2. Three mutually adjacent vertices would give three covers, sharing the two endpoints. Reduce modulo $M$. For each residue $g$ record a five-bit row indicating which of the five transmitter translates contain $g$. Either an endpoint hits, or at least two interior bits must be set.
3. [Triangle.lean](Triangle.lean) applies two finite inequalities to those rows. Rows at $g-t_i$ give a symmetric matrix. Rows at $g+t_i$ give a constant diagonal. For each pair of indices, translation by $-t_i-t_j$ identifies its two charge sums with arguments reversed. The two inequalities together imply $0\le384(75r-25M)$, a contradiction. This step permits arbitrary receiver spacing.
4. In the integer interval, consider the first hole missed by the endpoints. The interior transmitters covering it meet every edge. Smaller receiver positions for each such transmitter produce duplicate visits before that hole. If $H$ is the set of holes left by the endpoints and a given vertex, every neighbor $s$ must satisfy $H-s\subseteq R$. Counting one row and one column of those differences bounds the degree. [Geometry.lean](Geometry.lean) formalizes both counts.
5. [Graph.lean](Graph.lean) combines the degree bounds with triangle freedom. The proof removes vertices from the cover and uses a maximum independent set on the remaining graph. This gives the subtracted binomial term in the intermediate range.
6. [Attain.lean](Attain.lean) places endpoints at 0 and $M-r$ and takes receivers at $0,\ldots,r-1$. Put $\lfloor h/2\rfloor$ transmitters at $r-i$ and the other part of the split at $M-2r+j$, with indices starting at zero. Cross pairs with $i+j<D$ work. Extra installed transmitters can occupy unused interior sites. The upper bound proves equality.

## Fifteen bits with seven active transmitters

Fix $n=25$, $r=531$ and $M=1594$. A 15-bit word needs 32,768 choices.

| Receiver layout | Active | Valid choices | Fixed bits |
|---|---:|---:|---:|
| Best equally spaced layout at seven active | 7 | 32,395 | 14 |
| Gapped construction | 7 | 32,896 | 15 |
| Consecutive construction | 8 | 99,561 | 16 |

Six or fewer active transmitters never suffice. The endpoints are compulsory, leaving at most $\binom{23}{4}=8855$ words. For unit spacing, the five selected interior transmitters must meet both halves of the interior span to cover positions 531 and 1062. The least loss occurs at an 11–12 split, excluding $\binom{11}{5}+\binom{12}{5}=1254$ choices. Spacing greater than one forces selection of the transmitter at 1. [Bits.lean](Bits.lean) proves the upper bounds.

For the gapped witness use transmitter endpoints 0 and 48 and all odd positions 1 through 45. Use receivers at 0 through 47, at 1498 through 1545 and, between those blocks, at residues 2, 6 or 8 modulo 10. [Code.lean](Code.lean) proves that the finite bit-mask test is equivalent to covering exactly the target interval, then counts the actual subsets. [Results.lean](Results.lean) states the two activation minima in terms of the original physical sets.

**Scope.** The gapped witness shifts physical span from the transmitter side to the receiver side. The spans change from 1,063 and 530 to 48 and 1,545. The last two counts in the table are achieved counts, with no assertion that those particular word counts are maximal. These results concern exact support under the paper’s assumptions. They give no measurements of energy use, hardware cost, sensing accuracy or performance under noise.

## Verification

Use Lean and Mathlib 4.35.0, Python 3.10 or later, Bash, cmp and diff. From this directory run `bash replay.sh`. With a prebuilt Mathlib tree set LEAN_PATH to its library and dependency directories. Otherwise the script uses Lake and the pinned manifest. It recompiles the eleven local modules in a fresh temporary directory with warnings treated as errors. The public inputs needed by the finite certificate are in this folder. No solver is required.

**Trust boundary.** The two charge inequalities and the explicit layout counts use Lean’s `native_decide`, so those three checks trust Lean’s compiler. See the exact dependencies in [replay.txt](replay.txt). The other counting inequalities, including the split into 11 and 12, use symbolic proofs or kernel reduction. No proof placeholders are used.

The [177 charge records](triangle/charges.txt) expand into 1,656 nonzero labelled entries. The table only supplies candidate integers. [Charges.lean](Charges.lean) checks both inequalities over all relevant rows. The replay also recomputes the table, compares the generated source byte for byte, checks 18,186 admissible symmetric matrices and 1,180,368 admissible constant-diagonal matrices in [Python](triangle/verify.py), runs a [separate audit](review/audit_triangle.py), and independently [counts the explicit selections](bit/check.py). The auxiliary checks do not require Lean.

Prepared with OpenAI Codex.
