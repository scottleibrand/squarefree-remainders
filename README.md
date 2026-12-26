# Squarefree remainders and related research

[Research catalog](papers/) · [Theorem index](papers/index.json) · [Reuse the proofs](REUSE.md) · [Radar and bus scheduling](#applications)

## a(15) of OEIS A377587 is 2196376850869726373

[OEIS A377587](https://oeis.org/A377587) asks for the least odd integer `m > 1` for which none of the first `n` positive powers of two leaves a positive squarefree remainder. We extended [James Kerr’s computation of a(13) = 9579717479644589](https://github.com/QuantQJ/palomar-oeis-a377587) by two terms.

**Lean 4 proves that this example works. Establishing that it is the least such integer also requires the exhaustive C++ search.**

[Paper](paper/main.pdf) · [DOI 10.5281/zenodo.25386889](https://doi.org/10.5281/zenodo.25386889) · [LaTeX source](paper/main.tex) · [Evidence archive](https://github.com/scottleibrand/squarefree-remainders/releases/download/v1.2.0/Erdos-evidence-v1.2.zip)

[Plain-language overview](START.md) · [Exact numbers](results.csv) · [Reproduction](REPRODUCE.md) · [Lean statements for a(15)](A15/lean/Minimum15.lean) · [Earlier assumptions](lean/Finish.lean)

**Related Lean 4 papers and theorems** · [Theorem index](papers/index.json)

- [Squarefree remainders after omitting two powers of two](papers/two-omission/) · [DOI 10.5281/zenodo.25646559](https://doi.org/10.5281/zenodo.25646559)
- [Squarefree remainders after subtracting one power of two or several](papers/erdos-transfer/) · Erdős #11 · [Lean proof bundle](https://github.com/scottleibrand/squarefree-remainders/releases/tag/erdos-transfer-v1.0.0)
- [A uniform 5/8 error exponent for sums and differences of squarefree numbers](papers/uniform-pairs/) · [PDF](papers/uniform-pairs/pairs.pdf) · [Zenodo DOI 10.5281/zenodo.25646957](https://doi.org/10.5281/zenodo.25646957)
- [Two bounds for waiting for a squarefree remainder](papers/towell/) · Comparison with Towell · [Lean proof](papers/towell/lean/TowellSignedConclusion.lean)
- [Long runs of nonsquarefree remainders in shorter intervals](papers/run-spacing/) · [DOI 10.5281/zenodo.25460655](https://doi.org/10.5281/zenodo.25460655) · [PDF](papers/run-spacing/runs.pdf)
- [How often does a power of two leave a squarefree remainder?](papers/one-power-law/) · [DOI 10.5281/zenodo.25434083](https://doi.org/10.5281/zenodo.25434083)
- [Exact odd-prime residue covering endpoints from 61 to 89](papers/prime-coverings/) · [DOI 10.5281/zenodo.25434240](https://doi.org/10.5281/zenodo.25434240)
- [Growth thresholds for power-free translates (Property Q)](papers/power-free-translates/) · [Zenodo DOI 10.5281/zenodo.25403847](https://doi.org/10.5281/zenodo.25403847)
- [Squarefree pairs in progressions with error exponent 36/65](papers/squarefree-pairs/) · [Zenodo DOI 10.5281/zenodo.25403888](https://doi.org/10.5281/zenodo.25403888)
- [Squarefree tuples of growing size and joint prime-square divisibility](papers/squarefree-tuples/) · [Lean proof](papers/squarefree-tuples/Standalone.lean)
- [Sparse rulers in integer grids — exact two-set minimum and fixed-side growth rate](papers/sparse-rulers/) · [Lean bounds](papers/sparse-rulers/Grid.lean) · [Lean limit](papers/sparse-rulers/Limits.lean)
- [One squarefree residue class per block suffices](papers/exception-tests/Single-class.md) · [Lean proof](papers/exception-tests/lean/LinkPublic.lean)
- [A power saving from the cost of partial prime-square covers](papers/exception-tests/Cover-cost.md) · [Lean proof](papers/exception-tests/lean/CoreAnswer.lean)

[From the Republic of Factors to Erdős problem 11](blog/republic-of-factors/README.md) follows the idea from a merchant’s packing slip to the search for a(15). It includes the four-part illustrated story and a downloadable EPUB.

## Applications

- [Radar arrays and transmitter selection](applications/radar/) — exact codebook sizes for four active transmitters and a 15-bit example with seven active transmitters, with Lean proofs.
- [When changing the timetable saves a bus](applications/aachen/) — exact fleet sizes for the Aachen electric-bus benchmark, with schedules, lower bounds and Java replay instructions.
- [Zarr v3 shard alignment in xarray](applications/regression-checks/xarray/) — reproducible example, candidate patch and tests.

## From fourteen to fifteen

The first 15 positive exponents fail at **2196376850869726373**. Subtracting 2^16 succeeds. [Lean checks the example](A15/lean/Minimum15.lean) unconditionally. The minimum theorem uses two coverage assumptions, `Census14` for the earlier result and `MoreCoverage` for the extension.

Every failure through 15 must also fail through 14. We reused the 14-exponent search between the two endpoints. The [80 parts](A15/logs) produced 14,004 rows and [3,223 distinct candidates](A15/candidates.csv). Six required exponent 15. None required more. The [audit](A15/audit.txt) checks ranges and counts against a separate census. A shared omission could still evade these checks.

The exponent convention matters. Among primes, the first computed failure through positive exponents 1 to 14 is **1412264728428917323**. Subtracting 1 succeeds there. Allowing exponent zero, every prime below the new endpoint has a success through 14, under the same coverage assumptions. Among odd integers greater than one the computed least failure for 0 through 14 is **283730850597604673**. See Sections 7 and 8 of the [paper](paper/main.pdf).

Run `python3 A15/verify15.py` from the repository root to check the old and new certificates arithmetically. See the [extension instructions](A15/README.md) and [Lean checks](A15/lean.log). The [v1.1.0 deposit](https://doi.org/10.5281/zenodo.25367277) covers the original two searches.

## What Lean proves for a(14) without assuming search coverage

- **The run has length exactly 14.** For `N = 218243035014578023`, each `N − 2^k` for `k = 1, …, 14` has a prime-square divisor. At `k = 15` the remainder is squarefree. This gives the upper bound `a(14) ≤ N`. Exponent zero also succeeds and is outside the sequence’s definition. See the [arithmetic certificates](lean/Rare.lean#L33-L62) and [endpoint theorem](lean/Finish.lean#L88-L91).
- **The small cases and all 377 listed exclusions check out.** Lean proves that every odd integer from 3 through 16383 has a successful exponent at most 14. It also verifies a successful exponent for each smaller candidate on the [search list](evidence/exclusions14.csv). See [Small.lean](lean/Small.lean) and [AllRem14.lean](lean/AllRem14.lean).

## Coverage for a(14)

The remaining question is whether a smaller example could have escaped the list. For odd integers between 16384 and `N`, Lean [splits any possible example into two cases](lean/Finish.lean#L17-L43). The search uses a cutoff of 40000 on the prime `p` in a square divisor `p²`.

1. If at most one remainder lacks a prime-square divisor with `p ≤ 40000`, the [progression sieve](search/anchors.cpp) must include the integer on the checked list.
2. If two remainders have prime-square divisors with `p > 40000`, the [large-prime search](search/pair.cpp) must establish that at least one of the 14 exponents succeeds.

These are the two requirements of [`Census14`](lean/Finish.lean#L45-L48). The [search logs and audit](evidence/audit-full.txt) supply computational evidence for them. Lean proves [`minimum14`](lean/Results.lean#L11-L14) **assuming `Census14`**. The Lean kernel does not check the C++ enumeration itself.

See [Methods](METHODS.md) for the algorithm and [Reproduction](REPRODUCE.md) for the full search and Lean replay. For a quick arithmetic and list check, run

```sh
python3 A15/verify15.py
python3 search/compare_lists.py
```

## Related results

| Input | Exponents that all fail | Computed least example | First succeeding exponent in that convention |
|---|---|---:|---:|
| Odd integers greater than one | 1 through 15 | 2196376850869726373 | 16 |
| Odd integers greater than one | 1 through 14 | 218243035014578023 | 15 |
| Primes congruent to 7 modulo 36 | 0 through 11 | 118108586701384927 | 12 |

The prime-class search follows the exponent convention of [Harman and Paquin](https://arxiv.org/abs/2610.07214). Lean verifies the endpoint and excludes 2,870 smaller candidates using 2,415 proper divisors and 455 squarefree witnesses. [`minimumClass`](lean/Results.lean#L16-L20) assumes the separate [`Census7`](lean/Finish.lean#L50-L53) coverage statement. Read the CSV integers as exact integers or text to preserve every digit.

[Fourteen constructed integers](search/construct/examples.csv) have certified first successes as late as exponent 26 under the convention including exponent zero. Their [Lean certificates](lean/Construct.lean) establish these individual properties. The searches over selected assignments make no minimum claim.

## Background and verification

[Hercher](https://arxiv.org/abs/2411.01964) verified the positive-exponent statement for odd inputs below 2^50 and tabulated the first twelve terms. [Kerr’s archived computation](https://doi.org/10.5281/zenodo.24889451) established the thirteenth. The general conjecture remains open.

OpenAI Codex generated the research software and proofs under human direction. Recovery edition 1.1.0 reconstructs the algorithms from recorded code after loss of the original workspace. The rerun matched the historical counters. Repeating the same methods can preserve the same errors, so those matches alone cannot establish coverage. No priority or independent human verification is claimed.

The [arithmetic workflow](checks/arithmetic.yml) records the checks for this edition. The [clean Lean replay log](evidence/clean-lean.log) records the kernel checks.

## License

The code, proofs, documentation, evidence and paper in this repository are available under the [Apache License 2.0](LICENSE). James Campbell Ross Stuart Kerr’s [comparison program](search/bench/kerr.cpp) retains its [original license](search/bench/Kerr-LICENSE.txt).
