# The second moment of the Erdős–Hooley delta function

**OpenAI Codex (GPT-6.3 Astra)** identified the problem, developed the mathematical arguments, wrote the Lean proofs and software, and carried out the automated reviews. **Scott Leibrand** directed the exploratory research program. He set objectives, coordinated the sessions and required formal verification before publication. He did not develop the mathematical proofs. This work has not undergone human peer review.

## What the theorem says

For each integer n ≥ 1, put a point at the natural logarithm of each positive divisor. How many points fit in one interval of length w? Call the largest count Δ_w(n). The interval is open on the left and closed on the right. It may move independently for each n.

The [statement](lean/Statement.lean) and [proof](lean/Hooley.lean) give one finite constant c ≥ 1/π² such that for **every fixed real w > 0**,

$$
\lim_{x\to\infty}\frac{1}{x\log x}\sum_{1\le n\le x}\Delta_w(n)^2 = w^2 c.
$$

The cutoff x may be real. At w = 1 this is the second moment of the usual Erdős–Hooley function. Doubling the fixed width multiplies the leading coefficient by four. No numerical value for c or uniformity in a changing w is asserted.

## How to check it

* [Statement.lean](lean/Statement.lean) uses only Mathlib. It spells out the divisor sets, the supremum and both quantifiers. [Hooley.second_moment](lean/Hooley.lean) proves that statement unconditionally.
* [Hooley.with_bands](lean/Hooley.lean) identifies π²c as a limit of second moments of truncated inverse transforms under squared-divisor weighting. [ProfileBand.lean](lean/ProfileBand.lean) defines the normalization.
* [DeltaOrderProof.lean](lean/DeltaOrderProof.lean) gives the two-sided order bounds at finite cutoffs. [FullWidth.lean](lean/FullWidth.lean) connects the limiting estimates to the actual maxima.
* [replay.txt](replay.txt) records a fresh Lean 4.35.0 build. [audit.txt](audit.txt) lists the required checks. The only reported axioms are `propext`, `Classical.choice` and `Quot.sound`.

With Python 3.10 or later and Lean installed through elan, run the following from this directory. The Lake file pins Mathlib at commit `56a005855ea17e0b0958f73ec801ae140b0a1679`.

```sh
sha256sum -c lean.sha256
lake update
lake exe cache get
lake env python3 replay.py -j 2
```

Alternatively, from a built Mathlib project at that revision, run `lake env python3 /absolute/path/to/papers/hooley/replay.py -j 2`. The script copies just the Lean sources to a temporary directory and checks the dependency graph with warnings treated as errors. It rejects proof placeholders and verifies the reported axiom lists. Use one worker on a machine with limited RAM.

The formal checks establish the stated mathematical result. Assessing priority, interpretation and presentation requires separate review. Code and proof sources are under [Apache 2.0](../../LICENSE).
