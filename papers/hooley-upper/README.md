**Revision 2 is [here](v2/README.md) with the improved bound c < 1.133.** The files below document [version 1](https://hexagonmath.org/2612.11580v1).

# An upper bound for the second-moment constant of the Erdős–Hooley Delta-function

See the [paper](upper.pdf) and [LaTeX source](upper.tex). The result concerns the leading coefficient of the second moment at fixed positive logarithmic width. The unit-width equivalent and coefficient formula are due to [Yoon, Proposition 4.5(a)](https://doi.org/10.5281/zenodo.25510714). The Lean development extends [the fixed-width release, version 1.0.1](https://doi.org/10.5281/zenodo.25763504).

## What the proof establishes

[PeakUpper.Certificate.result](lean/Certificate.lean) takes a finite cover of a square by rectangles with positive heights, corner inequalities and a total area budget. It deduces a common coefficient strictly below 2.71 for every fixed positive width. This is a computer-assisted proof. The Lean theorem has an explicit certificate argument. The external computation supplies the certificate in the mathematical argument. The package does not construct a Lean term inhabiting that argument.

* [PeakTransfer](lean/PeakTransfer.lean), [Break](lean/Break.lean) and [Volterra](lean/Volterra.lean) work on the actual stick process. They control the maximum by the Fourier integral, factor the first bit and prove a convolution identity.
* [FourierCap](lean/FourierCap.lean), [Comparison](lean/Comparison.lean), [Harmonics](lean/Harmonics.lean), [Transform](lean/Transform.lean) and [Envelope](lean/Envelope.lean) give the Laplace transform bound. Only the cosine majorization and dyadic estimate from FourierCap are needed. Its preliminary 3.46 estimate is unused.
* [Plane](lean/Plane.lean) integrates using the full two-frequency plane. [Decay](lean/Decay.lean), [Tail](lean/Tail.lean), [Wedge](lean/Wedge.lean) and [Symmetry](lean/Symmetry.lean) prove the tail budget of 0.09 and the factor of eight.
* [Square](lean/Square.lean), [Cells](lean/Cells.lean) and [Certificate](lean/Certificate.lean) prove the coordinate change, exact polynomial test and cover argument. Overlapping rectangles are permitted.

## Arithmetic replay

Use a 64-bit Linux system with GCC, GMP development headers, and Python 3. From the extracted directory run

```sh
set -eu
sha256sum -c SHA256SUMS
g++ -std=c++17 -O3 -Wall -Wextra -Werror boxes.cpp -lgmpxx -lgmp -o boxes
./boxes > actual.txt
diff -u boxes.txt actual.txt
python3 verify.py > second.txt
diff -u result.txt second.txt
```

The main check is [boxes.cpp](boxes.cpp). Index the certificate by all ordered pairs of consecutive intervals, with the first axis as the outer loop. Starting at zero, positive steps run to the checked endpoint 2^50. Dividing the endpoints by 32 produces a cover of [0,2^45]². Every point belongs to at least one closed rectangle by consecutiveness. The interval containing an interior grid point may be chosen on either side. There are 1,472 intervals per axis and 2,166,784 rectangles. All coordinate expressions fit signed 64-bit arithmetic, including 64 times the step and linear forms at most 6 times the endpoint. Squares, products and shifts for the certificate use arbitrary-precision integers.

For each rectangle the returned integer h gives the height h/2^128. The program accepts the unit height immediately. Otherwise it checks the inequality of [Cells](lean/Cells.lean) after clearing denominators as in Section 5. In particular the last mixed factor takes the larger of b−c and d−a before squaring. A positive finite floating-point proposal can influence the choice of height. It cannot override the exact check. Reproduction on a different math library may change the last digits of the sum. Acceptance requires the exact inequalities and total budget on that run.

The [observed total](boxes.txt) divided by 2^138 is about 21.854920. The scale includes two factors of 32 for the area. This is below the budget 52932467367615531703514553/2^81 used in Lean. The sum from [verify.py](verify.py) is a separate enclosure using bit lengths of 512th powers and upper dyadic roots. The second line of [result.txt](result.txt) gives its compact bound, exactly the budget in Lean. The last three lines use a different tail estimate for comparison. The paper and Lean theorem use only the simpler 0.09 tail. The two algorithms choose different heights, so their totals should differ.

## Lean replay

Use Lean 4.35.0 and Mathlib at the revision in lakefile.toml. Build the public [Hooley source archive](https://scottleibrand.github.io/squarefree-remainders/hooley/hooley-sources.zip) with its replay.py --build-dir checked. The tested 109-module source is from squarefree-remainders commit d09ee0cc9250bd5dca524fe02dd12dd463e3ae88 under papers/hooley. Use absolute Mathlib search paths in LEAN_PATH, including the package dependencies. Run from this directory

```sh
python3 replay.py /absolute/path/to/hooley checked
```

Add --kernel for leanexport and nanoda_bin. This option uses [audit.txt](audit.txt). The clean Lean run is in [replay16.txt](replay16.txt). The proof sources and audit are independent of both numerical programs. A source build may need additional Mathlib objects including Analysis.Convolution and Analysis.Calculus.ParametricIntegral. To rebuild the paper use latexmk -pdf upper.tex.

The [independent kernel replay](kernel16.txt) checked 17 targets with 65,281 declarations in their dependency closure. The permitted axioms are propext, Classical.choice and Quot.sound.
