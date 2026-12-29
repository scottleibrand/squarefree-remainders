# Exact odd-prime residue covering endpoints from 61 to 89

[DOI 10.5281/zenodo.25434240](https://doi.org/10.5281/zenodo.25434240) · [Research catalog](../README.md)

[Paper](coverings.pdf) · [LaTeX](coverings.tex) · [Formal definitions](Check.lean) · [Hughes equalities](Bridge.lean) · [Certificates](certificates/)

## Seven further cases of Hughes’s Question 6(1)

Choose one residue for each odd prime q ≤ y. A target prime p is covered if its residue modulo some q is the chosen one. Strict coverage forbids using q = p. The endpoint is itself an odd prime, and all odd primes through it must be covered. Tyler B. Hughes calls the greatest relaxed endpoint z*(y) and the greatest strict endpoint Z(y).

| y | Z(y) = z*(y) | Next prime, impossible even relaxed | Covered odd primes | Weighted leaves |
|---:|---:|---:|---:|---:|
| 53 | 607 | 613 | 110 | 109 |
| 59 | 701 | 709 | 125 | 93 |
| **61** | **733** | 739 | 129 | 335 |
| **67** | **857** | 859 | 147 | 309 |
| **71** | **887** | 907 | 153 | 1,165 |
| **73** | **1,049** | 1,051 | 175 | 751 |
| **79** | **1,201** | 1,213 | 196 | 475 |
| **83** | **1,277** | 1,279 | 205 | 1,505 |
| **89** | **1,373** | 1,381 | 219 | 3,295 |

The first two rows are controls. [Hughes](https://mathdiscoveries.org/results/goldbach-residue-coverings) established 53. [Ununi1](https://github.com/Ununi1/goldbach-prime-coverings) established 23, 31 and 59. The [preprint, edition 6, p. 7](https://mathdiscoveries.org/static/papers/goldbach-residue-coverings/2026-12-06-v6/goldbach-residue-coverings-2026-12-06-v6-paper.pdf#page=7) asks for exact cases from 59 onward and separately asks about equality for every prime y ≥ 11 and long-term growth.

## What the proofs show

For y = 89, [the witness](endpoints/89.txt) has 23 residues. Read the first three entries as y, the endpoint and the next prime, then read the phases for q = 3, 5, …, 89 in increasing order. All phases are nonzero, so no prime covers itself. Every odd prime through 1,373 is hit. This proves the lower bound. A witness missing the next prime would only say something about that particular choice.

For the upper bound, the [certificate](certificates/proof89.json) excludes **all** choices through 1,381. Each split takes a remaining modulus and considers every residue, including zero. Discard targets already hit. At each leaf give live targets nonnegative integer weights. For each remaining modulus q take the largest sum of weights in any one class. If the sum of those maxima is strictly smaller than the total weight, even the relaxed rule cannot cover everything. The tree has 3,295 such leaves. This is the weighted capacity argument used by Hughes and Ununi1. Linear programming suggests weights only, with the accepted inequalities checked exactly.

[Check.lean](Check.lean) expresses the problem using a predicate on all odd primes and all phase functions. [Packed.lean](Packed.lean) checks the entire split tree using base-2²¹ arithmetic. [Bridge.lean](Bridge.lean) then proves the equalities for Hughes’s own `GoldbachResidueCoverings.zStar` and `ZStrict` using his actual maxima, including the fact that a maximizing vector exists. The statements are `GoldbachResidueCoverings.both53` through `both89` for the listed values. The [definitions](Hughes/Defs.lean) come directly from the author's repository. [narrow.py](narrow.py) changes only imports in a temporary copy. It removes the unused dependency on earlier certificates, drops an unnecessary interval import, and uses specific available tactics in place of the full tactic collection. Every mathematical declaration stays unchanged.


## Replay

From this directory run `bash replay.sh --integer` with Python 3. It checks all nine certificates using trial division and exact integer arithmetic. No optimizer is needed.

Run `bash replay.sh` with elan, Python 3 and Bash for the formal proofs. Lean and mathlib are pinned to 4.35.0. An existing compatible mathlib checkout can supply LEAN_PATH. The script generates the nine Fast modules from the certificates in build/ and checks the output of Bridge.lean against [the axiom reports](records/bridge.txt).

The [export record](records/exports.txt) and [kernel log](records/kernels.txt) cover the nine Endpoint.Exact proofs checked with Nanoda and Lean4Lean. Lean checked the additional translation to Hughes's definitions.

## Sources

The [upstream Lean project](https://github.com/mathdiscoveries/goldbach-residue-coverings) by Tyler B. Hughes supplies the two files in [Hughes](Hughes/) under its [Apache 2.0 license](Hughes/LICENSE). [Git blob IDs](records/sources.txt) identify the files. The build narrows imports in a temporary copy of Defs.lean.

Version 1.0.0 · 19 December 2026 · [Apache 2.0](LICENSE). OpenAI Codex generated the extension proofs, computations and exposition.
