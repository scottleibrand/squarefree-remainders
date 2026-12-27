# Two bits after a failed squarefree test with 64 available powers

27 December 2026 · [integer replay](Feedback.js) · [one bit](One-bit.md) · [Finite three-probe experiment](../binary/)

This experiment gives the chooser two subtractions from a list of 64 positive powers of two, starting with 2. It uses a model in which the original input has an independent uniform residue modulo each odd prime square. Both tries use those same residues. After a first loss the sender may learn every prime-square witness but can send only two bits. Four choices of reply suffice to use **98.8911% to 98.8912%** of the improvement that complete information gives over a fixed pair.

Put $r=n-2$ for the first remainder. If it is squarefree, stop. Otherwise use the first applicable row. Always subtract from the original n.

| Test on r | Second exponent | Odd prime squares with the same forbidden residue |
|---|---:|---|
| Neither 9 nor 25 divides r | 61 | 9 and 25 |
| Neither 9 nor 49 divides r | 43 | 9 and 49 |
| 25 does not divide r | 21 | 25 |
| All remaining cases | 2 | None |

The table is optimal among all ways of using four reply messages in this model. The result concerns two decisions about the same sampled input. It does not count actual exceptional integers in a band. In particular this is separate from a search for individual counterexamples.

## Menu comparison

Here G denotes the largest permitted exponent difference. The first exponent is 1. The gap is **one less** than the next exponent. We can start there without loss in the model by the symmetry described in One-bit. Each risk below is unconditional, including the chance of reaching the second test. The last column gives one optimal menu in order of preference, with gap 1 included whenever possible.

| G | Number of messages | Probability both fail | Gaps |
|---:|---:|---:|---|
| 63 | 1 | 0.024128628 to 0.024130357 | 1 |
| 63 | 2 | 0.014988525 to 0.014990501 | 6, 1 |
| 63 | 3 | 0.010766809 to 0.010768785 | 6, 20, 1 |
| 63 | 4 | 0.008440399 to 0.008442461 | 60, 42, 20, 1 |
| 63 | 5 | 0.008352446 to 0.008354509 | 60, 42, 6, 20, 1 |
| 63 | 6, already full feedback | 0.008264494 to 0.008266556 | 60, 42, 6, 20, 21, 1 |
| 256 | 4 | 0.007631237 to 0.007633299 | 60, 42, 220, 1 |
| 256 | 12, already full feedback | 0.007415227 to 0.007417289 | All 12 distinct change sets |

The advantage of full feedback includes the remaining restriction on the **available gaps**. The indefinitely growing-list value from One-bit is a different benchmark.

## Exact reduction

Use the [Lean short-gap certificate](https://github.com/scottleibrand/squarefree-remainders/blob/d1cec41c2a440454e086fc7b9d9a1257d385a273/papers/one-power-law/lean/CertRows.lean) and its [distance argument](https://github.com/scottleibrand/squarefree-remainders/blob/d1cec41c2a440454e086fc7b9d9a1257d385a273/papers/one-power-law/lean/Fresh.lean) as input. We also checked all 256 row products against $2^g-1$ directly. Through 256 only primes in
$$
 P=\{3,5,7,11,13,17,23,31\}
$$
can repeat. The respective orders are 6, 20, 21, 110, 156, 136, 253, 155. All other primes change for every available choice, so their identities cannot influence which option is best.

Set $t_C=\prod_{p\in C}(p^2-2)/(p^2-1)$, $\tau=t_{\rm all}$, $\rho=8/\pi^2$, $Q=\prod_{p\in P}(p^2-1)$ and $T=\prod_{p\in P}(p^2-2)$. For each gap form its set $C\subseteq P$ of changed primes **inside** P. Collapse duplicate actions and sort by decreasing $t_C$. For $A\subseteq P$ let C(A) be the first action in the menu with $A\subseteq C$. Then write
$$
 F(A)=Q\, t_{C(A)}\prod_{p\in A}\frac1{p^2-2},
$$
putting $F(A)=0$ when no action is feasible. These are integers. Sum [One-bit (1)](One-bit.md#1-what-the-first-loss-tells-us) over all witness sets outside P. For nonempty A, those witnesses are unrestricted and their factors cancel the common $t$ outside P. For empty A the outside set must be nonempty because the first try failed. This removes a fraction $\tau Q/T$. Thus the unconditional probability of a first loss rescued by the second test is
$$
 \frac{\rho}{Q}\left(\sum_{A\subseteq P}F(A)-F(\varnothing)\frac{\tau Q}{T}\right).
$$
Subtract this from $1-\rho$ for the double loss. At fixed G the best menu at each size is certified by comparing **affine** functions at both endpoints of the [One-bit.js](One-bit.js) enclosure for $\tau$. Even when the printed probability intervals overlap this comparison distinguishes the menus. Equal coefficients give genuine ties. The fraction of the improvement captured by four messages is a ratio of affine differences. Its denominator is positive at both endpoints. Evaluating the ratio there gives the percentage above. For G = 256 it is between 98.7075% and 98.7076%.

## Reproduction and separate check of the coding argument

Run `node One-bit.js` then `node Feedback.js` on Node 18 or later. Compare with [the first output](one.txt) and [the menu output](feedback.txt). The second program has the first program's outward bounds on $\tau$ and $\rho$ as inputs. It enumerates 63 and 4,095 nonempty menus of distinct change sets respectively. Its finite comparison is a program check, using the previously checked list of possible repeaters.

The first half of Feedback.js also checks a separate property of enlarging the set of omitted factors. This experiment restricts the entire model to the first seven odd primes and uses powers 2, 3 and 4 on the moduli. For each gap budget 6, 63, 256 and 5,000 and each nonempty witness set, select one optimal gap. Record a maximal prime power omitted per witness. For every superset of the resulting omissions from the finite list of possible maximal powers, optimize again subject to the stronger omissions. Compare the ratio of success factors with the product of the separate extra-change factors by exact integer arithmetic. All **1,304,448** tests passed. This checks the finite decision step and does not certify any asymptotic coding theorem.

## What is checked in Lean?

For the 64-power row, [TwoBitMenu.lean](TwoBitMenu.lean) uses only Std. From this directory run

```sh
lean -DwarningAsError=true TwoBitMenu.lean
```

At Lean 4.35.0 [the output](TwoBitMenu.txt) lists only `propext`. The five tests check the reduction of 63 gaps to six actions for the indicated three squares, the integer subtotals, the policy on all eight possible hit patterns, strict optimality among menus of size at most four at both endpoints and the two endpoint bounds on the benefit fraction. Independent replays gave the same axiom reports. The derivation of the score from the independent model, the reduction to the three squares, and the analytic enclosure for the infinite product are separate. The larger menu and the 1,304,448 comparisons are JavaScript checks.

Scott Leibrand · OpenAI Codex generated the analysis, exposition and checks. [Apache 2.0](../../../LICENSE).
