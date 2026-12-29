# Squarefree remainders after omitting two powers of two

[DOI 10.5281/zenodo.25646559](https://doi.org/10.5281/zenodo.25646559) · [Research catalog](../README.md)

For each odd integer, list the powers of two below it, starting at 2. Omit two entries and subtract the sum of the rest. How often does every choice fail to leave a positive squarefree remainder?

We prove that the failure proportion converges exactly when no finite set of distinct odd primes admits a covering of the positive exponents by one residue class per prime modulo the multiplicative order of 2 modulo its square. If the proportion converges, its limit is zero. Otherwise, stopping at the end of a binary block and stopping a quarter of the way through the next give different limits.

The paper extends the criterion to any fixed positive number of omissions. It also gives results on the mean and variance of the fraction of successful choices and on simultaneous guarantees across different numbers of powers. The existence of the covering and Erdős problem 11 remain open here.

[Paper](paper.pdf) · [TeX](paper.tex) · [Earlier one-power result](https://github.com/scottleibrand/squarefree-remainders/tree/main/papers/one-power-law)

## Proof guide

* [PrefixStatement](statements/PrefixStatement.lean) and [ZeroStatement](statements/ZeroStatement.lean) give the failure criterion and the two limiting proportions. In the formalization r is the number taken in the comparison problem, so two omissions correspond to r = 1.
* [SingleStatement](statements/SingleStatement.lean) gives the moment comparison including a single omission.
* [BudgetPeakStatement](statements/BudgetPeakStatement.lean), [BudgetStatement](statements/BudgetStatement.lean) and [SlopeStatement](statements/SlopeStatement.lean) give the strict thresholds and the one-power exception bound.

These files are reading copies. The complete projects are [SingleCounts](proof/SingleCounts.zip) for the first two items and [FrontierCounts](proof/FrontierCounts.zip) for the third. We retain the exact archives checked during development, including their original internal review notes. The first line of each [Single](proof/SingleClean.txt) and [Frontier](proof/FrontierClean.txt) log identifies the corresponding archive by SHA-256.

## Replay

Run `sha256sum -c SHA256SUMS` here. Unzip each project separately. In its root run `bash replay.sh` with Lean 4.35.0, Python 3, Bash and GNU coreutils. Lake can fetch Mathlib v4.35.0 and its cache. For the six additional export checks use a fresh extraction and `bash replay.sh --all` with the checker binaries on PATH as described in each archive. The checks cover the Lean statements. The paper gives a separate exposition. Build the PDF with `tectonic paper.tex`.

Version 1.0.0 · [Apache 2.0](LICENSE). OpenAI Codex generated the arguments, exposition and proof code.
