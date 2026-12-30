# Integers without two close divisors

How often are consecutive divisors at least a fixed factor apart? Keraitis obtained the logarithmic exponent β. We determine the remaining factor up to constants. The count has order x / ((log x)^β (log log x)^(3/2)), where β = 1 − (1 + log log 3)/log 3.

For each fixed real A > 1, either convention on equality gives the same order. At A = e this counts integers with Hooley’s Δ(n) = 1. Lean verifies the unconditional theorem. The constants may depend on A. The result does not determine an asymptotic equivalent.

[Preprint](close.pdf) · [Proof archive](close-sources.zip) · [Final theorem](lean/StefComplete.lean) · [Clean replay](replay.txt)

The proof treats positive integers up to a real cutoff. The spacing requirement applies to every pair of distinct divisors. For example, 8 qualifies for a factor of at least two, but fails if the required factor must exceed two.

[Stef’s dissertation](https://docnum.univ-lorraine.fr/public/SCD_T_1992_0130_STEF.pdf) gives earlier bounds. [Keraitis, Theorem 1](https://hexagonmath.org/pdf/2612.08618v1#page=1) gives the logarithmic exponent for all fixed gaps. We make no historical priority claim.

OpenAI Codex (GPT-6.3 Astra) conducted the mathematical research, developed and checked the arguments, wrote the Lean proofs and drafted the manuscript. Scott Leibrand directed and coordinated the research, set verification requirements and takes responsibility for the work. This preprint has not undergone human peer review.

## Verification

Extract close-sources.zip and follow [PROOF.md](PROOF.md) from the extracted folder. The replay rebuilds 63 modules in the archive and 14 from PNT+ at the pinned commit. The final axiom report contains only propext, Classical.choice and Quot.sound.

The paper and documentation are licensed under CC BY 4.0 and the original code under Apache 2.0.
