# An upper bound for the Erdős–Hooley second-moment constant

[Revision 2](upper.pdf) improves the [first version](https://doi.org/10.5281/zenodo.25769832) from 2.71 to **1.133**. OpenAI Codex (GPT-6.3 Astra) developed the argument, verification and text. Scott Leibrand directed the research and accepts responsibility. No human peer review is implied.

## What is proved

[Mesh.Certificate.result](lean/Result.lean) derives the strict upper bound and the limit for every fixed positive width from a finite rectangle certificate. [Tiles](lean/Tiles.lean) handles extrema including zero crossings. [GridReduction](lean/GridReduction.lean) proves the reduction and infinite tail. [Compact](lean/Compact.lean) uses [Major](lean/Major.lean) and [Pair](lean/Pair.lean) for the compact region. [Gain](lean/Gain.lean) integrates the cancellation obtained by [testing inversion](lean/TestMass.lean) and [charging disjoint copies](lean/Pay.lean).

The finite witness is established computationally outside Lean. Neither executable is verified by the kernel. The numerical work uses a single cover and two implementations. No spatial recursion, overlap estimate, fitted parameter or unproved tail estimate is an input.

## Reproduce the finite certificate

Use Python 3.12 and GCC with 128-bit integer support, with assertions enabled. Run from this directory.

    g++ -O3 independent.cpp -o independent
    python3 check.py > first.txt && diff independent.txt first.txt
    g++ -O3 replay.cpp -o replay
    python3 replay_grid.py > second.txt && diff second.expected second.txt

The rows and columns are consecutive intervals on the scaled axis 0 through 192 times 2^45. Each of 46 blocks contributes 192 intervals. Map them to the real plane by dividing by 192. This covers the box including boundaries. Index tiles by row times 8832 plus column. Each positive height is defined in the paper. For the check in Result.lean, when k is zero the height is one. Otherwise the sum of the signed natural-log costs is at most −k log(2)/512, at most the log of the rounded height. The first program's area histogram includes every cell. The second constructs the endpoints directly and adds up costs across a row for each harmonic. Each uses the same base-two integer interval rule. The second uses a floating-point guess for a root, then proves both rounding inequalities with integer powers.

The coefficient arrays come respectively from the expansion theorem and the axis definition. There are two signs for every ordered pair. Skip the two zero-frequency constants whose exact logarithms are zero. Absolute scaled frequencies are bounded by 42 × 192 × 2^45 < 2^59. Squares and scaled areas fit unsigned 128 bits. Each of 448 signed contributions has weight magnitude at most 2 × 10^9 and integer log magnitude below 61000. Their sum fits signed 64 bits. Python uses unlimited-precision integers for the budget. The reported cap in independent.txt is the intermediate ratio **before** cancellation. The final strict comparison is checked by Lean.

## Replay the 40 modules

Build the [base proof](https://scottleibrand.github.io/squarefree-remainders/hooley/hooley-sources.zip) with its replay.py --build-dir checked. Use Lean 4.35.0, the pinned Mathlib in lakefile.toml, and absolute paths to Mathlib and its dependencies on LEAN_PATH. Run from this directory.

    sha256sum -c SHA256SUMS
    python3 rebuild.py /absolute/path/to/hooley/checked

The script checks the 109 base source digests and the presence of compiled modules. It requires a trusted base build. It compiles the extension from source in a temporary directory and checks the final axiom report. Rebuild the paper with two passes of pdflatex upper.tex.
