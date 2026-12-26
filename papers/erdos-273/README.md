# Erdős #273 · A sharp 55,440-period bound and Codex handoff

26 December 2026 · Computational research draft for independent review

**[Weighted follow-up and replay](weighted.md)** · Seven of the 19 starts have stronger necessary gap bounds under the Pérez–Afwallah comparisons. The largest gain is 72 gaps in 371. The original local minima below are unchanged.

## Main result

Let L = 55,440 = 720 × 7 × 11. Among the divisors m of L with m+1 prime and m ≥ 4, choose any subset and one residue per chosen modulus. Let G count the residues modulo L that survive these classes.

* **G ≥ 7,804**, attained by the witness labelled 427 in [check.cpp](check.cpp).
* **G ≥ 7,959** unless all of 4, 6, 10, 12, 16 and 18 occur and the only intersecting pairs among those six are (4,10) and (10,16). The witness labelled 429 attains 7,959 outside that graph.
* With the five starting phases and the parity of 10 fixed as in Pérez's 339 representative, **G ≥ 8,885**, sharply. With the extra restrictions given below the three separate sharp values are 9,168, 9,236 and 8,885.

These finite statements use no assumptions from the external long-range estimates. We used the earlier work to choose the problem, constraints and search method. No claim of priority or independent formal verification is made.

**Implication for any hypothetical full cover.** The classes with moduli not dividing L must have a combined reciprocal sum at least 7804/55440, about 14.08%. If their sum is strictly below 7959/55440 then the six-modulus graph above is forced. In case 339 the required outside sum is at least 8885/55440, about 16.03%. Average over a common multiple of L and all remaining moduli to see this. The 7,804 gaps are whole progressions that the other moduli collectively have to cover. A gap can be shared across many outside moduli, and a single modulus can hit many gaps.

**Comparison.** Afwallah's 5,040 result gives 871 gaps for the 25 eligible divisors. Lift it to 11 copies and deduct the full capacities of the 18 new classes. That gives only 11 × 871 − 5,094 = 4,487 guaranteed gaps on the enlarged period. The new bound gains 3,317 on that comparison. It preserves the actual overlap between the 7 and 11 coordinates. This is a restriction on possible covers, and leaves the unrestricted existence question open.

## Reproduce

Run from this directory with any C++17 compiler. There are no dependencies beyond the standard library. The code is integer-only. The witness vectors are in increasing order of actual modulus.

```sh
c++ -std=c++17 -O3 -Wall -Wextra -pedantic check.cpp -o /tmp/check273
/tmp/check273 --witnesses
/tmp/check273 -1
/tmp/check273 -2
/tmp/check273 339
/tmp/check273 6
/tmp/check273
```

The quick mode checks placements by directly marking all 55,440 residues. The full mode verifies all 24 lower bounds and their witnesses, returning nonzero on an unclosed leaf or a mismatch. IDs −1 and −2 are the two global statements. IDs 0, 6, 35 are the additional 339 cases. The 19 remaining IDs are the numbers of single hits, S, in Pérez's list. The initial exploratory program used bit masks and branched on 11 first. The committed replay uses integer weights and branches on 7 first for both global claims and all 19 starts. It reverses orientation for the three extra cases for speed. Both orientations were checked on those three. The same symmetry argument underlies both searches.

## Why the lower bound works

### Reduction to a smaller grid

Adding missing classes can only reduce G. For the second bound, if any of the six are absent, complete the six so the graph differs. Choose another modulus from the six and change whether the missing class meets its class. Agreement modulo their gcd gives an intersection, opposite parity prevents one. Add all other missing classes arbitrarily. Thus the second bound also applies with omissions. For a fixed start, extend any missing constrained classes in an allowed way.

By CRT each of the 720 base residues x has a grid with 7 × 11 points. Every eligible modulus has a unique form below. In each row of this table d divides 720.

| Modulus | Count | Action when x agrees modulo d |
|---|---:|---|
| d | 13 | Removes the whole grid |
| 7d | 12 | Removes one row |
| 11d | 10 | Removes one column |
| 77d | 8 | Removes one point |

The verifier generates these lists arithmetically. It searches the 13 common classes first. At any prefix, a remaining modulus can hit at most the largest number of still-free base residues in any one allowed class modulo d, times its row, column or point size. These upper bounds can only decrease. Deducting all of them gives a lower bound for G. When trying a particular next class, replace its maximum with the actual hit count. A branch that cannot beat the supplied witness closes.

### Symmetry and the exceptional graph

The unrestricted searches translate the class at 4 to zero. For each parity separately permute children of any fixed low-digit address in base 2, 3 or 5 while transporting higher digits. Every modulus is even, so this preserves the family of classes of each modulus. At level h = 2 p^j a parent has modulus h/p. If a child has not been used by any previous class specifying that level at that parent, it can be renamed to the first unused child. Previously fixed classes are unchanged. This is the purpose of `canonical`. In the translated 339 searches parity is fixed and disjointness from the class of 16 is invariant because 16 is already fixed.

The second search checks all 15 pairwise intersections after the first six placements using agreement modulo gcd. Only the graph of the explicitly listed 427 start is skipped. The search does not assume a reduction to 19 possibilities. The 429 witness lies outside the graph since 4 and 10 have opposite parities there.

### The weighted projection step

For each free x start with width 7. Branch on just the projected residues modulo d of the 7d classes. Give every hit a fresh row at each x until the width reaches zero. This deliberately permits different choices of the 7-coordinate in different grids, which can only help coverage. After r hits the width is max(0,7−r).

For each 11d class maximize the **sum of current widths** over one residue modulo d. That is an upper bound on its additional contribution in the relaxed grids. This remains safe even if the true rows coincide. Formally, with c projected column hits the actual number of free points before the point classes is at least max(0,7−r) × max(0,11−c). Subtracting all column credits gives the weaker lower bound max(0,7−r) × (11−c). Deduct the full maximum number of free base hits for every 77d class. Relaxing the point choices cannot invalidate a lower bound.

At a partial row assignment the unassigned rows get their maximal unweighted credit and column credits use current widths. Future assignments only reduce widths. The opposite orientation exchanges 7 and 11 throughout. All lower bounds close without needing to choose actual row or column addresses. The direct witnesses supply those addresses and prove attainment.

This adapts the split-and-weight approach in the repository's prime covering certificates. The weights here are the numbers of surviving addresses, recomputed after each choice. They require no fitted multipliers or floating-point tolerances.

## Exact results for Pérez's representatives

The six residues below are in the order 4, 6, 10, 12, 16, 18. Fixing the parity of 10 suffices because translation by multiples of 144 preserves the other five residues and cycles through all five choices at 10. S is a label on this list, not an invariant that classifies arbitrary inputs. Each row is independently conditional only on its displayed start. Exhaustiveness of the list for full covers would require the external exclusions.

| S | Start | Sharp G |
|---:|---|---:|
| 356 | 0 0 1 2 1 1 | 8971 |
| 339 | 0 0 1 2 1 4 | 8885 |
| 390 | 0 1 1 2 1 0 | 8833 |
| 381 | 0 1 0 2 1 3 | 9055 |
| 407 | 0 1 1 2 1 3 | 8611 |
| 389 | 0 1 1 2 2 0 | 8532 |
| 382 | 0 1 0 2 2 3 | 8690 |
| 423 | 0 1 1 2 2 3 | 8004 |
| 371 | 0 1 0 3 1 0 | 9349 |
| 366 | 0 1 1 3 1 0 | 9333 |
| 365 | 0 1 0 3 1 3 | 8995 |
| 405 | 0 1 0 3 1 5 | 8624 |
| 376 | 0 1 0 3 2 0 | 8751 |
| 395 | 0 1 1 3 2 0 | 8422 |
| 387 | 0 1 0 3 2 3 | 7972 |
| 401 | 0 1 1 3 2 3 | 7967 |
| 427 | 0 1 0 3 2 5 | 7804 |
| 429 | 0 1 1 3 2 5 | 7959 |
| 375 | 0 1 0 3 3 5 | 9290 |

The 375 row fixes only the six initial classes. Afwallah's conditional exclusion of the final 375 representative uses additional constraints.

### Translated 339

Translate by one, then normalize 10 to zero. Set residues at (4,6,10,12,16,18,36,72) to (1,1,0,3,2,5,11,b). Require even phases at 22, 28, 30, 40, 42 and 60, with the phase at 40 different from 2 modulo 8. These are the precise extra constraints used here.

| b | Sharp G | Extra gaps relative to 8,885 |
|---:|---:|---:|
| 0 | 9,168 | 283 |
| 6 | 9,236 | 351 |
| 35 | 8,885 | 0 |

Thus under Afwallah's 58-pair reduction, if the outside reciprocal sum is less than 9168/55440, only the four odd-odd pairs can survive. If it is less than 9236/55440, the b=6 representative is excluded. These implications depend on the external reduction. The local numbers themselves follow by direct enumeration.

## Codex handoff

1. Reimplement the lower bounds independently, focusing on the parity-dependent child symmetry. Use the project's Lean approach to certify the finite split tree or a recomputable trace. Require a real witness for every sharp claim. Compare the three 339 cases in both orientations.
2. **Prioritize the 427 graph.** Compute a Pareto frontier for its surviving counts by parity and residue modulo 3. A 7,804-gap layout might concentrate its survivors where Pérez's assignment inequalities make them expensive to cover. Do not substitute the minimizing layout for all others. Optimize each dual test over all placements or use exhaustive case splits.
3. **Feed outside classes back into the test.** For a fixed survivor set U modulo L and outside modulus m, put g = gcd(m,L). A single class can cover at most (g/m) times the largest count of U in any one residue modulo g, measured in units of whole L-progressions. Replace counts with sums of nonnegative weights for a dual test. This is the same weighted capacity check used here. Retain a proved bound for the infinite tail and avoid charging any class twice. The unweighted reciprocal sum over unrestricted available moduli alone is insufficient.
4. **Cross-check 339 against the current branch.** Afwallah's December 26 work treats the three representatives and additional assignments. Try the odd-odd b=35 branch first for the smallest possible gap count, and b=6 first to try to exclude an entire representative. Reconcile compressed region definitions with actual CRT coordinates. Verify the numerical hypotheses from Pérez's separate archive before using the long-range results unconditionally.
5. Compare later public commits and check attribution before release. Keep this a research branch until independent review. The original unrestricted #273 remains open in this work.

## Sources and prior work

These URLs pin the sources read. Afwallah's default branch trails the work on `feat/correlaciones-339`.

Pérez, case list and normalization
https://github.com/sergiopereez/erdos-273/blob/ff658dfaf78d287990fbaa31e8f9812d2f5d7bf0/CASES.md

Pérez, notes and external certificate archive
https://github.com/sergiopereez/erdos-273/blob/ff658dfaf78d287990fbaa31e8f9812d2f5d7bf0/notes/README.md
https://github.com/sergiopereez/erdos-273/releases/tag/notes-1-25-v1

Afwallah, 5,040 search, symmetry and finite tests
https://github.com/srfahd/erdos-273/blob/0b9ad547cadf0eeb1c2d89a1397353e89d33f663/patterns/README.md
https://github.com/srfahd/erdos-273/blob/0b9ad547cadf0eeb1c2d89a1397353e89d33f663/patterns/verify.cpp

Afwallah, configuration 339 and local overlaps
https://github.com/srfahd/erdos-273/blob/0b9ad547cadf0eeb1c2d89a1397353e89d33f663/patterns/case339/README.md
https://github.com/srfahd/erdos-273/blob/0b9ad547cadf0eeb1c2d89a1397353e89d33f663/patterns/case339/overlap.md
https://github.com/srfahd/erdos-273/blob/0b9ad547cadf0eeb1c2d89a1397353e89d33f663/patterns/meet339/README.md
https://github.com/srfahd/erdos-273/blob/0b9ad547cadf0eeb1c2d89a1397353e89d33f663/patterns/residual339/README.md

Afwallah, support, conditional 375 exclusion and smoothness
https://github.com/srfahd/erdos-273/blob/0b9ad547cadf0eeb1c2d89a1397353e89d33f663/patterns/support/README.md
https://github.com/srfahd/erdos-273/blob/0b9ad547cadf0eeb1c2d89a1397353e89d33f663/patterns/case375/README.md
https://github.com/srfahd/erdos-273/blob/0b9ad547cadf0eeb1c2d89a1397353e89d33f663/cut/after/README.md

Repository precedents for weighted capacity certificates and squarefree windows
https://github.com/scottleibrand/squarefree-remainders/blob/d1cec41c2a440454e086fc7b9d9a1257d385a273/papers/prime-coverings/README.md
https://github.com/scottleibrand/squarefree-remainders/blob/d1cec41c2a440454e086fc7b9d9a1257d385a273/papers/squarefree-windows/Covers.md

Problem statement
https://www.erdosproblems.com/273

## Reference output

The last two columns count common-prefix visits and projection nodes, respectively. Runtime depends on compiler and hardware. Output sorted by numeric ID.

```text
PASS -2 gaps 7959 prefixes 169456 splits 1473179
PASS -1 gaps 7804 prefixes 65459 splits 459255
PASS 0 gaps 9168 prefixes 186575 splits 363564
PASS 6 gaps 9236 prefixes 156754 splits 444629
PASS 35 gaps 8885 prefixes 47613 splits 145865
PASS 339 gaps 8885 prefixes 167093 splits 487619
PASS 356 gaps 8971 prefixes 181268 splits 375170
PASS 365 gaps 8995 prefixes 22018 splits 1103298
PASS 366 gaps 9333 prefixes 78544 splits 177891
PASS 371 gaps 9349 prefixes 79822 splits 363387
PASS 375 gaps 9290 prefixes 45615 splits 807611
PASS 376 gaps 8751 prefixes 112657 splits 3992312
PASS 381 gaps 9055 prefixes 145092 splits 848523
PASS 382 gaps 8690 prefixes 193389 splits 892385
PASS 387 gaps 7972 prefixes 14621 splits 603357
PASS 389 gaps 8532 prefixes 162149 splits 443600
PASS 390 gaps 8833 prefixes 87685 splits 317257
PASS 395 gaps 8422 prefixes 51802 splits 156654
PASS 401 gaps 7967 prefixes 20553 splits 90614
PASS 405 gaps 8624 prefixes 95994 splits 680705
PASS 407 gaps 8611 prefixes 56470 splits 137557
PASS 423 gaps 8004 prefixes 102779 splits 759521
PASS 427 gaps 7804 prefixes 20854 splits 388561
PASS 429 gaps 7959 prefixes 60174 splits 1156084
```

OpenAI Codex and ChatGPT generated this draft and its checker. The sharp bounds are computational claims for review. The finite replay is independent of the large external certificate files.

