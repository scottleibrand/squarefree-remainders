# Squarefree remainders after subtracting powers of two

Computational evidence, recovery edition 1.1.0. OpenAI Codex generated the research software and proofs under human direction. The comparison program by James Campbell Ross Stuart Kerr retains its [Apache 2.0 license](search/bench/Kerr-LICENSE.txt).

[Paper](paper/main.pdf) · [LaTeX source](paper/main.tex) · [Evidence archive](https://github.com/scottleibrand/squarefree-remainders/releases/download/v1.1.0/Erdos-evidence-v1.1.zip)

[Plain-language overview](START.md) · [Exact numbers](results.csv) · [Reproduction](REPRODUCE.md) · [Lean statements](lean/Results.lean) · [Search assumptions](lean/Finish.lean)

| Input | Exponents that all fail | Computed least example | First succeeding exponent in that convention |
|---|---|---:|---:|
| Odd integers greater than one | 1 through 14 | 218243035014578023 | 15 |
| Primes congruent to 7 modulo 36 | 0 through 11 | 118108586701384927 | 12 |

The first calculation concerns [A377587](https://oeis.org/A377587). The second uses the convention in [Harman and Paquin](https://arxiv.org/abs/2610.07214). Import the integers in the CSV as exact integers or text. Floating point conversion can change the final digits.

[Hercher](https://arxiv.org/abs/2411.01964) verified the positive-exponent statement for odd inputs below 2^50 and tabulated the first twelve terms. [Kerr](https://doi.org/10.5281/zenodo.24889451) reported a(13) = 9579717479644589. The new endpoint is approximately 22.78 times that value. Exponent zero also succeeds at the new endpoint. A separate example gives a(15) ≤ 2196376850869726373. The lower bound a(15) > 218243035014578023 depends on the search.

## Evidence and limits

Each active failed subtraction above the small starting range must have a prime-square divisor. [Methods](METHODS.md) describes how the code accounts for the possibilities. In the odd search the final 378 candidates include 377 certified exclusions. In the class search 2,415 proper divisors and 455 squarefree witnesses exclude 2,870 of 2,871 candidates. The Python verifier checks the arithmetic without third-party packages. Lean verifies the arithmetic, the starting ranges and the conditional minimum statements. The two C++ coverage hypotheses remain explicit.

The previous cloud workspace was unavailable. This edition reconstructs its algorithms from the recorded code and generates fresh evidence. The original evidence archive cannot be recreated byte for byte. Historical counters are preserved for comparison. Reusing the same methods can preserve the same errors. Neither the counting cross-checks nor related implementations constitute an independent proof of search coverage. No priority or human verification is claimed. The universal conjecture remains open.

## Further examples

[Fourteen constructed integers](search/construct/examples.csv) have certified first successes as late as exponent 26 under the convention including exponent zero. Their [Lean certificates](lean/Construct.lean) establish these individual properties. The searches over selected assignments make no minimum claim.

## License

The code, proofs, documentation, evidence and paper in this repository are available under the [Apache License 2.0](LICENSE). Kerr’s [comparison program](search/bench/kerr.cpp) retains its [original license](search/bench/Kerr-LICENSE.txt).

The [arithmetic workflow](checks/arithmetic.yml) records the checks for this edition. To run the checks locally, follow [REPRODUCE.md](REPRODUCE.md).
