# a(14) of OEIS A377587 is 218243035014578023

[OEIS A377587](https://oeis.org/A377587) asks for the least odd integer `m > 1` for which none of the first `n` positive powers of two leaves a positive squarefree remainder. We extended [James Kerr’s computation of a(13) = 9579717479644589](https://github.com/QuantQJ/palomar-oeis-a377587) by one term.

**Lean 4 proves that this example works. Establishing that it is the least such integer also requires the exhaustive C++ search.**

[Paper](paper/main.pdf) · [LaTeX source](paper/main.tex) · [Evidence archive](https://github.com/scottleibrand/squarefree-remainders/releases/download/v1.1.0/Erdos-evidence-v1.1.zip)

[Plain-language overview](START.md) · [Exact numbers](results.csv) · [Reproduction](REPRODUCE.md) · [Lean statements](lean/Results.lean) · [Search assumptions](lean/Finish.lean)

## What Lean proves without assuming search coverage

- **The run has length exactly 14.** For `N = 218243035014578023`, each `N − 2^k` for `k = 1, …, 14` has a prime-square divisor. At `k = 15` the remainder is squarefree. This gives the upper bound `a(14) ≤ N`. Exponent zero also succeeds and is outside the sequence’s definition. See the [arithmetic certificates](lean/Rare.lean#L33-L62) and [endpoint theorem](lean/Finish.lean#L88-L91).
- **The small cases and all 377 listed exclusions check out.** Lean proves that every odd integer from 3 through 16383 has a successful exponent at most 14. It also verifies a successful exponent for each smaller candidate on the [search list](evidence/exclusions14.csv). See [Small.lean](lean/Small.lean) and [AllRem14.lean](lean/AllRem14.lean).

## What the exhaustive search establishes

The remaining question is whether a smaller example could have escaped the list. For odd integers between 16384 and `N`, Lean [splits any possible example into two cases](lean/Finish.lean#L17-L43). The search uses a cutoff of 40000 on the prime `p` in a square divisor `p²`.

1. If at most one remainder lacks a prime-square divisor with `p ≤ 40000`, the [progression sieve](search/anchors.cpp) must include the integer on the checked list.
2. If two remainders have prime-square divisors with `p > 40000`, the [large-prime search](search/pair.cpp) must establish that at least one of the 14 exponents succeeds.

These are the two requirements of [`Census14`](lean/Finish.lean#L45-L48). The [search logs and audit](evidence/audit-full.txt) supply computational evidence for them. Lean proves [`minimum14`](lean/Results.lean#L11-L14) **assuming `Census14`**. The Lean kernel does not check the C++ enumeration itself.

See [Methods](METHODS.md) for the algorithm and [Reproduction](REPRODUCE.md) for the full search and Lean replay. For a quick arithmetic and list check, run

```sh
python3 verify.py
python3 search/compare_lists.py
```

## Related results

| Input | Exponents that all fail | Computed least example | First succeeding exponent in that convention |
|---|---|---:|---:|
| Odd integers greater than one | 1 through 14 | 218243035014578023 | 15 |
| Primes congruent to 7 modulo 36 | 0 through 11 | 118108586701384927 | 12 |

The prime-class search follows the exponent convention of [Harman and Paquin](https://arxiv.org/abs/2610.07214). Lean verifies the endpoint and excludes 2,870 smaller candidates using 2,415 proper divisors and 455 squarefree witnesses. [`minimumClass`](lean/Results.lean#L16-L20) assumes the separate [`Census7`](lean/Finish.lean#L50-L53) coverage statement. Read the CSV integers as exact integers or text to preserve every digit.

For the next term, [`nextWitness`](lean/Results.lean#L37-L40) gives `a(15) ≤ 2196376850869726373` unconditionally. The [lower bound](lean/Results.lean#L42-L50) `a(15) > 218243035014578023` depends on `Census14`.

[Fourteen constructed integers](search/construct/examples.csv) have certified first successes as late as exponent 26 under the convention including exponent zero. Their [Lean certificates](lean/Construct.lean) establish these individual properties. The searches over selected assignments make no minimum claim.

## Background and verification

[Hercher](https://arxiv.org/abs/2411.01964) verified the positive-exponent statement for odd inputs below 2^50 and tabulated the first twelve terms. [Kerr’s archived computation](https://doi.org/10.5281/zenodo.24889451) established the thirteenth. The general conjecture remains open.

OpenAI Codex generated the research software and proofs under human direction. Recovery edition 1.1.0 reconstructs the algorithms from recorded code after loss of the original workspace. The rerun matched the historical counters. Repeating the same methods can preserve the same errors, so those matches alone cannot establish coverage. No priority or independent human verification is claimed.

The [arithmetic workflow](checks/arithmetic.yml) records the checks for this edition. The [clean Lean replay log](evidence/clean-lean.log) records the kernel checks.

## License

The code, proofs, documentation, evidence and paper in this repository are available under the [Apache License 2.0](LICENSE). James Campbell Ross Stuart Kerr’s [comparison program](search/bench/kerr.cpp) retains its [original license](search/bench/Kerr-LICENSE.txt).
