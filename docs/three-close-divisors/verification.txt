# Integers without three close divisors

How many integers up to x have no three divisors in a fixed multiplicative window? Let R count those for which every triple d < e < f satisfies Ad ≤ f. At A = exp(1), this counts the integers with Hooley’s Δ at most two.

[Paper](triples.pdf) · [Zenodo record family](https://doi.org/10.5281/zenodo.25825339) · [Source archive](triples-sources.zip) · [Main theorem](lean/Remainder.lean) · [Numerical bounds and uniformity](lean/TriplePaper.lean) · [Replay instructions](PROOF.md) · [Verification report](replay.txt)

With T = log log x, the answer for each fixed A > 1 is

    R = x exp(−C T^(1/3)) / ((log x)^β T^(p+o(1))).

**Version 2** bounds the error explicitly. Let F be the expression above with the o(1) omitted and put L = log T. For positive constants c and D, eventually

    c F / L^(20(1−β)) ≤ R ≤ D L^5 F.

These powers bound the remaining uncertainty. They do not identify a fourth asymptotic term. See Section 8 of the paper.

The estimate includes an Airy correction larger in the log count than the final power of T. The same bounds hold with either convention at equality and uniformly on each fixed closed ratio interval inside (1,∞). We do not obtain a limiting prefactor. The exact constants are on page 2. These strict enclosures are verified in Lean.

| Coefficient | Lower endpoint | Upper endpoint |
|---|---:|---:|
| β | 0.001135132382713655 | 0.001135132382713656 |
| C | 0.076002110736457206 | 0.076002110736457207 |
| p | 0.795248646187809233 | 0.795248646187809234 |

Allowing a nearby pair changes the problem. If the pair differs in fewer prime factors, it leaves more ways to construct a third divisor. The proof balances the cost of finding such a pair against the number and overlap of those extensions. The [earlier two-divisor paper](https://doi.org/10.5281/zenodo.25814880) excluded even a single close pair. This result concerns exceptional integers at fixed width. The typical spacing problem in shrinking windows is different.

OpenAI Codex (GPT-6.3 Astra) conducted the mathematical research, developed and checked the arguments, wrote the Lean proofs and drafted the manuscript. Scott Leibrand directed and coordinated the research, set verification requirements and takes responsibility for the work. This preprint has not undergone human peer review. We make no claim of historical priority.

The text and documentation are licensed under CC BY 4.0 and the original code and proofs under Apache 2.0.
