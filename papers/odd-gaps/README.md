# Sharp bounds for consecutive integers covered by residue classes with odd or mixed moduli

[Paper](odd.pdf) · [LaTeX](odd.tex) · [Research page](https://scottleibrand.github.io/squarefree-remainders/odd-gaps/) · [Zenodo DOI 10.5281/zenodo.25694057](https://doi.org/10.5281/zenodo.25694057)

Ten residue classes with odd moduli can cover 242 consecutive integers without covering all integers. They cannot cover 243. We give the exact maximum for any number of classes and for individual upper bounds on the powers of two dividing their moduli. Repeated moduli are allowed. At least one integer must be missed. The matching examples optimize over the permitted moduli. For a fixed list of moduli the bound can be strict.

Put F(2s) = 3ˢ and F(2s+1) = 2·3ˢ. With r odd moduli the maximum run is F(r) − 1. With ceilings dᵢ on the exponents of two, let cⱼ count ceilings at least j+1. Use b = min(r, minⱼ (j+cⱼ)) over nonnegative j. The answer becomes 2ᵇ F(r−b) − 1.

[OddRunMixed](statements/OddRunMixed.lean) treats arbitrary natural starting points. Translate by a multiple of the common period for the integer version. [OddRunSharp](statements/OddRunSharp.lean) builds the binary prefix and the odd tail. Section 5 assigns the rows to individual ceilings. The finite inequalities are checked within Lean.

The [optional integer calculation](odd_gap.py) runs with the Python standard library. To check the table generator as well, use a fresh directory.

```sh
python3 -B odd_gap.py | diff -u odd_gap.txt -
tmp=$(mktemp -d)
python3 -B prices.py "$tmp"
unzip -p LeanSources.zip OddRunPrices.lean | cmp - "$tmp/OddRunPrices.lean"
```

## Verification

With elan and Python 3.10+ in this directory, run

```sh
sha256sum -c SHA256SUMS
lake exe cache get
lake env python3 replay.py
```

The [replay script](replay.py) compiles all 25 [project modules](LeanSources.zip) in a fresh directory with Lean and Mathlib 4.35.0. It checks the reading copies and compares all 35 [axiom reports](Replay.txt). Use LEAN_JOBS=1 to reduce peak memory.

Scott Leibrand. OpenAI Codex generated the arguments, exposition and Lean proofs. [Apache 2.0](LICENSE).
