# Strong vector sum-intersection with two coordinates per side

Theorem 1 is proved for the original unsaturated inequalities. Base defines Two.System, Events counts order events using six permutations, Small bounds the noncentral case, Center and Upper cover the central case. Lower builds both examples on Bool × Bool. Check the matching quantifiers in Two.upper and Two.lower. The latter chooses the larger construction for each positive q.

Pivot proves the role bound and test reduction. Gap takes ordered tags as a hypothesis. The interval-chain choice is an explanation in the paper. Chains gives the original common-shift argument. Bridge checks local translations and Tight gives the fixed-sum lower bound via a polynomial injection. The asymptotic notation summarizes finite estimates. Optional python3 two.py probes the construction and a restricted orientation case. It is outside the proof.

## Reproduction

Use Elan with Lean 4.35.0, the included Mathlib lockfile, and TeX Live with Latin Modern. From a clean extraction run

    sha256sum -c SHA256SUMS
    lake exe cache get
    lake env bash replay.sh
    export SOURCE_DATE_EPOCH=1798588800
    pdflatex -halt-on-error paper.tex
    pdflatex -halt-on-error paper.tex

Compare theorem dependencies with check.txt. The recorded replay used prebuilt Mathlib at the pinned revision. TeX and font versions can affect PDF bytes.

OpenAI Codex (GPT-6.3 Astra) conducted the mathematical research, wrote the code and paper and performed automated review. Scott Leibrand directed the work. Scott Leibrand accepts responsibility for publication. Lean proofs and manuscript are released under Apache 2.0.
