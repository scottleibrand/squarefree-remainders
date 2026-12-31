# Integers without three close divisors

## Statement map

For version 2 start with [Remainder](lean/Remainder.lean). TripleCount.threeDivisorRemainder gives positive constants outside the eventual quantifier and the quantifier over ratios. The upper power 5 comes from [HardJoint](lean/HardJoint.lean) via [HardTime](lean/HardTime.lean). The lower loss 20(1−β) comes from [FineCount](lean/FineCount.lean) via [FineVolume](lean/FineVolume.lean). TripleCount.measuredError bounds the signed error in the last exponent. [ReleaseSharp](lean/ReleaseSharp.lean) imports these and the version 1 proof together.

For the original estimates start at [TriplePaper](lean/TriplePaper.lean) and [TripleRelease](lean/TripleRelease.lean). The theorem TripleCount.threeDivisorLaw quantifies over a real ratio A greater than one, a positive real error ε, and all sufficiently large real cutoffs x. It compares three explicitly finite counts through the natural floor of x. The width for the half-open logarithmic windows is log A. The zero lower endpoint for n is excluded. Ad ≤ f is required for every triple of distinct divisors d < e < f. The more restrictive count S uses Ad < f. The formula uses T = log log x, a denominator T^(p+ε) for the lower bound and T^(p−ε) for the upper bound. TripleCount.measuredLimit states the limit of the residual exponent. TripleCount.beyondPowers compares the exceptional count to every fixed power correction after the leading logarithmic exponent.

* [TripleJoint](lean/TripleJoint.lean) joins the arithmetic bounds at a single root. [TripleCompleteLower](lean/TripleCompleteLower.lean) discharges the geometric lower estimate. [JointWalk](lean/JointWalk.lean) discharges the corresponding upper estimate. [RealCount](lean/RealCount.lean) and [RealLimit](lean/RealLimit.lean) convert the integer band to a real-cutoff estimate and a limit.
* [Root](lean/Root.lean), [BendConclusion](lean/BendConclusion.lean) and [TripleProfile](lean/TripleProfile.lean) handle the integral equation and uniqueness. [TripleMeshArea](lean/TripleMeshArea.lean), [TripleAirySum](lean/TripleAirySum.lean), [TripleTiltPrice](lean/TripleTiltPrice.lean) and [TripleWindowMass](lean/TripleWindowMass.lean) define the coefficients. [AiryRecessive](lean/AiryRecessive.lean) and [AiryZero](lean/AiryZero.lean) specify the normalization. TripleCount.decimalIntervals checks all six rational endpoints by [TripleDigits](lean/TripleDigits.lean) and [ArcCoefficient](lean/ArcCoefficient.lean). TripleCount.uniformBand checks both endpoint conventions uniformly on each fixed closed interval [a,b] with 1 < a ≤ b. TripleCount.Endpoint.expansion gives the expression with an error tending to zero in the final power.
* [TripleUpper](lean/TripleUpper.lean) and [TripleMesh](lean/TripleMesh.lean) implement the two arithmetic transfers. [CapUnbounded](lean/CapUnbounded.lean) and [CapCover](lean/CapCover.lean) implement the upper stopped searches and coverage. [TripleTentRealize](lean/TripleTentRealize.lean) and [TripleShapeCost](lean/TripleShapeCost.lean) construct the lower schedule. [TripleTerminal](lean/TripleTerminal.lean) handles the endpoint constraints. [BendNovel](lean/BendNovel.lean) and [BendPhysical](lean/BendPhysical.lean) give the walk comparisons. Each conditional estimate is applied with its hypotheses proved in the final dependency graph.

## Replay

Use Python 3.10 or newer and Lean 4.35.0. On Linux, in a fresh extraction of triples-sources.zip, run

    sha256sum -c SHA256SUMS
    here="$PWD"
    git clone --depth 1 --branch v4.35.0 https://github.com/leanprover-community/mathlib4.git mathlib
    git clone --depth 1 --branch v4.35.0 https://github.com/AlexKontorovich/PrimeNumberTheoremAnd.git pnt
    cd mathlib
    lake exe cache get
    lake env python3 "$here/replay.py" "$PWD" "$here/pnt" --jobs 3
    cd "$here"
    bash typeset.sh

Use a clean Mathlib checkout at 56a005855ea17e0b0958f73ec801ae140b0a1679 with its pinned dependencies. Build the imported libraries from source if a cache is unavailable. PNT+ is read with git show at 127b50e33f6033e2147921167a117af96d9ba4ea. The preparation step removes the LeanArchitect documentation annotations, checks the named declaration lists and preserves the license. No PNT+ files are bundled. The replay checks all 463 Lean input hashes against inputs.sha256 and builds the 449 bundled modules and 14 prepared dependencies in a fresh directory. Only propext, Classical.choice and Quot.sound are allowed in the final axiom reports. The input check alone (--inputs-only) does not validate the proof.

For an additional independent kernel check append --kernel to the replay command. This requires leanexport and nanoda_bin on PATH with the 3.1.0 export format. The optional step exports the dependency closure of the fifteen named results in kernel.py, including the final real-cutoff theorem, to a temporary file. Allow additional disk and memory for the export. The kernel checks the proof terms. It does not validate the authors' interpretation of the theorem, bibliography, scripts, or prose.

Typesetting requires pdfLaTeX, Latin Modern, microtype, geometry, mathtools, fancyhdr, amsthm and hyperref. PDF byte identity depends on the TeX environment.

OpenAI Codex (GPT-6.3 Astra) did the mathematical research, formalization, automated checks and writing under Scott Leibrand's direction. No human peer review is claimed.

Text and documentation © 2026 Scott Leibrand, [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Original code and proofs are under [Apache 2.0](LICENSE). Dependencies retain their own licenses.
