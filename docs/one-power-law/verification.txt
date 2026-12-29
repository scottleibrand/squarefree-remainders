# How often does a power of two leave a squarefree remainder?

[DOI 10.5281/zenodo.25434083](https://doi.org/10.5281/zenodo.25434083) · [Research catalog](../README.md)

For an odd input n consider the positive powers of two below n. What fraction leave a positive squarefree remainder? The distribution across odd inputs has a limit. The limit has no point masses at positive fractions. A possible mass at zero is exactly the failure density, which is positive precisely when there is a finite covering by the relevant order classes. An individual large counterexample is a different question. This does not settle [Erdős #11](https://www.erdosproblems.com/11).

[Paper](one-power.pdf) · [LaTeX](one-power.tex) · [Formal statement](lean/AtomLawQuestion.lean) · [Combined proof](lean/AtomRound.lean) · [Verification record](CHECKS.md)

The limiting mean is 8/π². Among odd inputs, the limiting fraction for which every legal positive exponent fails is at most 4 × 10⁻⁵¹⁴. A positive fraction of failures would be equivalent to a finite cover of the exponents by residue classes modulo the multiplicative orders of 2 modulo odd prime squares. Even density zero would allow isolated failures.

Version 1.0.0 · 19 December 2026 · [Apache 2.0](LICENSE). OpenAI Codex generated the argument, exposition and project code. See [third-party sources and adaptations](lean/PrimeInput/SOURCES.md) and [notice](lean/PrimeInput/NOTICE).

## Interpreting the results

The Lean functions `histogram` and `law` count odd inputs **per integer**. At threshold 1 the total is 1/2. Double these functions to get the distribution conditioned on odd inputs. All the percentages below use that second convention.

* For the limiting distribution every median lies strictly between 76% and 79% of the powers. The upper bound at 76% is 43.245683% of odd inputs. The lower bound at 79% is 57.673158%.
* For a threshold of 80% the corresponding fraction of odd inputs lies between 59.053823% and 63.857061%.
* These are computational enclosures for the limiting distribution. They carry no rate for a particular finite input range. See CHECKS.md for the scope of the formal proof.

## Lean replay

From this directory with Bash, Python 3, sha256sum and elan installed, run `bash replay.sh`. Use `bash replay.sh --all` for the six-checker replay of the export. This requires Lean 4.35.0 and Mathlib v4.35.0. An existing checkout can supply LEAN_PATH. Otherwise the script uses Lake to get dependencies.

Start with `lean/AtomLawQuestion.lean`, `lean/AtomZeroQuestion.lean` and `lean/AtomPrimeQuestion.lean`. The combined theorem is `LocalLaw.checked_distribution` in `lean/AtomRound.lean`. The non-Wieferich input is adapted from [David Martinez's Lean project](https://github.com/davidamartinez/non-wieferich-density/tree/92cab52cc817d28910149a2696a3158f805a257d), building on Henrik Bachmann. See `lean/PrimeInput/SOURCES.md`, LICENSE and NOTICE in the archive for the upstream sources and alterations.

## Numerical reproduction

In the repository folder with Python 3 and a C++17 compiler, run

```sh
python3 verify.py --large
python3 bounds.py --out build/bounds.csv
cmp bounds.csv build/bounds.csv
python3 bench.py --runs 7 --out build/timings.csv
```

`exact.py` contains two reference algorithms. Direct enumeration provides a third check on small inputs. The graph algorithm merges assignments with identical pairwise incompatibilities. The comparison algorithm removes shifts by translation. Both compute exact histograms in integers. In seven paired runs at prime cutoff 31, the C++ graph calculation took a median of 0.226 seconds against 4.073 for the translation code. Including I/O reduced the speedup to 8.88×. Small cases were roughly tied. These are in-project comparisons on a shared Linux host.
