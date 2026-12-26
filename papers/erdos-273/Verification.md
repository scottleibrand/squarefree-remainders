# Reproducing the bounds for Erdős 273

For a quick check of the three layouts giving equality, run `python3 frontier/frontier.py`. It counts total gaps G and gaps H in residue 5 modulo 6 by marking each of the 55,440 positions. It also prints 8G+H and 9G+H.

| G | H | 8G+H | 9G+H |
|---:|---:|---:|---:|
| 7804 | 2551 | 64983 | 72787 |
| 7806 | 2533 | 64981 | 72787 |
| 7807 | 2525 | 64981 | 72788 |

The two exhaustive lower bounds imply the exact minimum of λG+H for λ ≥ 8 by interpolation and G ≥ 7804. The first two layouts make the coefficient 9 sharp. See the [calculation](frontier/Frontier.md).

## Full verification

Use Bash, C++17, Python 3.10 or later with assertions enabled, sha256sum and diff. To include the Lean implications use elan with the pinned Lake project.

~~~sh
lake exe cache get
bash replay.sh --lean
~~~

Use `bash replay.sh` alone for the computational checks. Run from a clean checkout. Compiling without assertions or passing optimized Python mode is unsupported. No network access is needed for the finite calculations.

## Independent replay, 26 December 2026

* Recompiled [the baseline](check.cpp) and the separate [projection search](frontier/fibers.cpp) with Apple Clang at -O3. Both verified all 24 bounds. [prepare.py](frontier/prepare.py) pins the source SHA-256 and recovers all claims from the explicit witnesses. Its older hash was corrected to match the public file after checking that the generated claims agree.
* Reproduced the slope 8, 9 and 16 lower certificates, [equality counts](frontier/ties.txt) and [profiles](frontier/profile.txt). The two orientations agree on all 58,237 projected count vectors in the 427 check. The ties log follows input order.
* Rebuilt the 11-smooth tail weights from exact fractions. Both prefix orders reproduced the [same 19 rows](frontier/smooth.txt). Columns are start, unweighted gap floor, unweighted residual in trillionths, conditional floor and conditional residual in trillionths. The calculation also reproduces the [earlier six-class table](escape.csv).
* Replayed [all eight weighted checks](frontier/weighted-replay.txt) starting from [fees.txt](fees.txt). These are conditional on the [listed comparisons and fee derivation](weighted.md#external-hypotheses). This run did not derive the external estimates, regenerate the fees or repeat the separate exclusion for 375.
* Lean 4.35.0 checked [Grid.lean](frontier/Grid.lean) with warnings fatal. All eight [axiom reports](frontier/Grid.txt) matched. Lean checks conditional inequalities. The exhaustive traversals, symmetries and numeric inputs are computational evidence outside Lean.

[Main result and credits](README.md) · [Sharp tradeoff](frontier/Frontier.md)
