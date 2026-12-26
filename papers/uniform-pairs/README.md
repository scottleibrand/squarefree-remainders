# A uniform 5/8 error exponent for sums and differences of squarefree numbers

[Paper](pairs.pdf) · [Zenodo DOI 10.5281/zenodo.25646957](https://doi.org/10.5281/zenodo.25646957) · [GitHub release](https://github.com/scottleibrand/squarefree-remainders/releases/tag/uniform-pairs-v1.0.0) · [LaTeX](pairs.tex) · [Lean project](UniformCounts.zip) · [Clean replay](UniformClean.txt)

How often can two positive squarefree integers add to a given number, or occur a given distance apart? We prove a uniform error bound of O(X^(5/8 + ε)) for both counts. The same bound holds when we stop the count early. Here X bounds both integers, and the implied constant depends only on ε.

For a target or separation m and a cutoff L, the predicted count is L times a product over primes p. The local factor is 1 − 1/p² when p² divides m and 1 − 2/p² otherwise. The sum counts ordered representations. For differences the cutoff applies to the smaller integer, with L + m ≤ X.

This improves the uniform exponent 7/11 in the squarefree case of Julia Brandes’s Theorem 1 by 1/88. Stronger estimates are available for fixed differences and for some one-sided errors. The proof combines a fourth moment on actual solutions with a square sieve. It also gives a comparison for bounded functions of the prime-square divisibility records.

The archive includes the paper, LaTeX source, Lean 4.35.0 proofs, verification log and arithmetic checks. OpenAI Codex generated the arguments, exposition and proof code.

## Proof guide

* [Definitions](statements/PairSeriesStatement.lean) and [full counts](statements/PairSeriesConclusion.lean) include the prime 2 and count both orders for unequal summands.
* [Separate cutoffs](statements/PairSeriesInitial.lean) are covered by PairSeries.prefixes.
* [Labelled prime-square records](statements/PairFullCompare.lean) are covered by PairFull.general. At any given prime all centers share a single residue.

These are reading copies. The ZIP retains the complete project exactly as tested, including the original development notes. See [Brandes, Theorem 1](https://arxiv.org/pdf/1505.07031#page=2) and Appendix B of the paper for the comparison.

## Verification

Run `sha256sum -c SHA256SUMS` here. The first line of UniformClean.txt gives the SHA-256 of UniformCounts.zip. The recorded build compiled 410 modules, validated 389 axiom reports and passed six export checks.

Unzip UniformCounts.zip separately and run `bash replay.sh` in UniformCounts with Lean 4.35.0, Python 3.10+, Bash and GNU coreutils. Lake can fetch Mathlib v4.35.0 and its cache. For all six additional checkers, use a fresh extraction and `bash replay.sh --all` with the tools listed in the archive on PATH.

For the arithmetic checks use Python with SymPy and run `python3 pairs_check.py` beside the TeX file and ZIP. Compare stdout with [PairArithmetic.txt](PairArithmetic.txt). Use `tectonic pairs.tex` to rebuild the paper.

Version 1.0.0 · [Apache 2.0](LICENSE)
