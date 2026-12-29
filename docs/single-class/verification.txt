# One squarefree residue class per block suffices

Suppose we could count exceptions to [Erdős’s one-power problem](README.md) only among squarefree inputs congruent to 7 modulo 36. How much could that tell us about **all** odd inputs? Above the exponent $28/43$, a bound on this sample gives the same exponent for the full count. We can even choose the sparsest sample separately in every block.

Write $E(X)$ for the count of positive odd exceptions through X, testing all $2^e<n$ including $2^0$. For each $c$ coprime to 36, let $S_c(L)$ count the exceptions in $(2^L,2^{L+1}]$ that are themselves squarefree and congruent to $c$ modulo 36.

## Theorem

Fix $\beta>28/43$. The following bounds are equivalent.

1. $E(X)=O(X^\beta)$.
2. For one fixed reduced class $c$ modulo 36, the squarefree exceptions in that class through X number $O(X^\beta)$.
3. $\min_{(c,36)=1} S_c(L)=O(2^{\beta L})$.

The second bound then holds for every reduced class. In the third bound the implied constant is uniform in L. Each block may use a different one of the twelve classes.

At $\beta=28/43$ the fixed-class equivalence holds with the bound required for **every** exponent $\beta+\varepsilon$, $\varepsilon>0$, on both sides. The theorem gives no exact endpoint estimate. The [earlier squarefree transfer](lean/FibreQuestion.lean) used $2/3$ for this threshold. The improvement concerns squarefree inputs. Restricting inputs to primes is a different problem, as in [Harman and Paquin’s study of primes congruent to 7 modulo 36](https://arxiv.org/abs/2610.07214).

## Why one class controls the rest

For every $\varepsilon>0$, uniformly over reduced classes and all sufficiently large L, the [local comparison](lean/LinkScale.lean) gives

$$
E(2^{L+7})-E(2^{L+6})
\le 2304 S_c(L)+O_\varepsilon(2^{(28/43+\varepsilon)L}).
$$

For example, the observations in $(2^{10},2^{11}]$ would correspond to the block $(2^{16},2^{17}]$ under this indexing. The estimate is asymptotic. The six-block shift comes from the six invertible residues modulo 9.

Choose $\varepsilon$ smaller than $\beta-28/43$ and take the minimum over c. The third bound now controls each later block. Summing a geometric series gives the first bound. The other implications follow by restricting the count and comparing the block with its upper endpoint.

### Where the local comparison comes from

1. **Encode failures.** For each prime p record a residue modulo $p^2$. A match with $2^j$ means that p blocks exponent j. A match with zero means the input itself fails squarefreeness. The [distribution estimate](lean/FarUniform.lean) lets us compare counts with a model of independent uniform residues across primes. This avoids assuming independence between neighboring integers.
2. **Shift the exponents.** Start with the event that an odd input fails exponents 1 through $L+6$. Condition on its residue u modulo 9. If u is a unit, choose $1\le a\le6$ with $2^a c\equiv u\pmod9$. Such a choice exists because 2 generates the units modulo 9. Otherwise 3 cannot block any power, so any shift in this range works. The segment from a through $a+L$ includes a witness for each target exponent 0 through L after shifting.
3. **Keep the input squarefree.** For $p>3$ write the original residue as $2^a t$ modulo $p^2$. Multiplication by $2^a$ permutes these residues. A match at $a+j$ becomes a match at j. The residue $t=0$ could never have supplied such a match, so substituting a nonzero residue preserves every existing match. Excluding zero costs at most a factor $(1-1/p^2)^{-1}$ per prime. The [averaging](lean/LinkAverage.lean) and [rotation](lean/LinkRotate.lean) arguments bound the product by 2.
4. **Count the factors.** Prescribing c modulo 4 and 9 costs a factor 36. Averaging over u and retaining the original oddness factor of one half cancels the factor 2 above. The [model comparison](lean/LinkModel.lean) thus costs 36. The later block is 64 times as long, giving $36\cdot64=2304$.
5. **Return to integers.** The [target count](lean/LinkCount.lean) includes the test at zero for squarefreeness of the input and all powers from 1 through $2^L$ for the remainders. The [dyadic estimate](lean/PriceScale.lean) and [scale comparison](lean/LinkScale.lean) control the error with exponent $28/43+\varepsilon$.

[Formal statements](lean/LinkQuestion.lean) · [Proof for fixed and varying classes](lean/LinkAnswer.lean) · [Replay instructions](README.md)
