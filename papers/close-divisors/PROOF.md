# Integers without two close divisors

## What to check

Read StefPrime.matching_order at the end of lean/StefComplete.lean. It has no walk hypotheses. For every fixed real A > 1 it gives positive upper and lower constants, eventually for all real cutoffs, for both conventions on equality. It also gives the same order for the count with maximum one in each fixed positive log-window width. StefEndpoints defines OrderReal and target. The constants can depend on A. There is no claim of a leading constant.

StefCap and StefDecay prove the upper walk estimate. StefSlice, StefCyclic, StefReward, StefCosts, StefMarked and StefComplete prove the matching lower walk estimate. The formal proof uses a penalized walk to control the first cost and proves the stated order independently of any expository simplifications. The replay checks the final declaration for unexpected axioms.

StefEndpoints and StefWindows implement real cutoffs, both conventions for equality, and the maximum number of divisors in a half-open log interval. StefLocal reduces the upper interval estimate to Soft. StefDiscrete constructs this scalar function from the integer-step Decay estimate. This avoids any continuous-time walk. StefComparison and StefPolynomial use a finite sum over interval sets. StefBoxes and StefWindow apply it to jumps of Chebyshev's function. StefLowerTransfer uses the finite path weights. Some additional modules are component checks and are outside the dependency chain of the final implication.

## Replay

Use Lean 4.35.0 and Python 3.10 or newer. Use a clean Mathlib checkout at 56a005855ea17e0b0958f73ec801ae140b0a1679 with compiled dependencies. Pin PrimeNumberTheoremAnd at 127b50e33f6033e2147921167a117af96d9ba4ea (tag v4.35.0). From the extracted directory run

    sha256sum -c SHA256SUMS
    here="$PWD"
    git clone --depth 1 --branch v4.35.0 https://github.com/leanprover-community/mathlib4.git mathlib
    git clone --depth 1 --branch v4.35.0 https://github.com/AlexKontorovich/PrimeNumberTheoremAnd.git pnt
    cd mathlib
    lake exe cache get
    lake env python3 "$here/replay.py" "$PWD" "$here/pnt"
    cd "$here"
    bash typeset.sh

Where the cache is unavailable use a source build of the Mathlib imports. The checker expects a populated LEAN_PATH from the Mathlib environment. JOBS defaults to three. The fourteen PNT+ files are taken from the pinned Git objects and compiled in a fresh temporary directory. The preparation script removes LeanArchitect documentation syntax, checks the list of named declarations and preserves the upstream Apache 2.0 license. PNT+ itself is credited in the paper. No third-party sources are bundled. Typesetting requires pdfLaTeX, Latin Modern, microtype, geometry, mathtools, fancyhdr, amsthm and hyperref. PDF byte identity depends on the TeX environment.

The proof source and writing were produced by OpenAI Codex (GPT-6.3 Astra) under Scott Leibrand's research direction. Independent automated checks are not peer review.

Text and documentation © 2026 Scott Leibrand, CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/). Original code and formal proofs licensed under Apache 2.0 (https://www.apache.org/licenses/LICENSE-2.0). External dependencies retain their own licenses.
