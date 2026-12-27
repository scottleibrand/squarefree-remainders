# A conditional gap in the number of exceptions to Erdős problem 11

[Paper](gap.pdf) · [Zenodo DOI 10.5281/zenodo.25675928](https://doi.org/10.5281/zenodo.25675928) · [LaTeX](gap.tex) · [Lean sources](LeanSources.zip) · [Replay](Replay.txt) · [Apache 2.0](LICENSE)

Call an odd integer an exception if subtracting **every** power of two smaller than it, including 1, fails to leave a squarefree integer. We count 1 by convention. Could the number of exceptions up to X grow like X^0.8?

Under either of two unproved conditions on base-two Wieferich primes, **no**. The answer depends on θ, the infimum of the fraction of exponents left uncovered by finite collections of congruence classes. Each odd prime p supplies at most one class modulo the order of 2 modulo p². Measure the fraction over a full common period.

* **θ > 0.** For every ε > 0 the count is O(X^(5/8 + ε)). This direction follows from the [simultaneous threshold estimate](https://doi.org/10.5281/zenodo.25648385) without any extra assumption.
* **θ = 0.** Under either test, for every fixed δ > 0 and 0 < ε < 1, every integer interval (b, b+r] in [0,X] of length r ≥ X^δ contains at least r^(1−ε) exceptions once X is sufficiently large. In particular the global count is X^(1−o(1)). This allows zero density.

Neither test chooses a branch or resolves [Erdős problem 11](https://www.erdosproblems.com/11).

## Two sufficient conditions

Let K(d) count base-two Wieferich primes for which 2 has order d modulo the prime square. All logs are natural. Either test suffices on its own.

1. **Weighted sum (L).** Sum K(d) × (1 + log² K(d)) × ν(d) / d over d ≥ 2 with K(d) positive. Require a finite sum, where ν(d) is the product of exp(2q^(−1/8)) over distinct primes q dividing d.
2. **Unweighted tail (S).** For some A ≥ 1 require K(d) ≤ exp(A)(1 + log d)^A for all d ≥ 2 and the sum of K(d)/d for d ≥ y to be at most A / log log y for all sufficiently large y.

A near-cover can use enormous primes. Under either condition we show that, when θ vanishes, periods up to z suffice to leave a fraction o(1/log z) uncovered. Translate these classes to cover most of the first L exponents, taking z near L^(1/4). Give each remaining exponent a fresh prime. The resulting product has logarithm o(L). The Chinese remainder theorem then gives a whole residue class of exceptions up to X, with modulus X^o(1) that may vary with X.

## Verification

Use Python 3.10 or later, elan, Lean and Mathlib 4.35.0 in this directory. Run the checksum check before building. The replay compiles the sources into an empty temporary directory, treats warnings as errors and compares axiom reports including multiplicities. It defaults to two concurrent processes. Set GAP_JOBS=1 for lower memory use.

```sh
sha256sum -c SHA256SUMS
lake exe cache get
lake env python3 replay.py
```

The [weighted theorem](statements/SplitSharper.lean) and [unweighted theorem](statements/TameBridge.lean) are in namespace ShiftGap.Price.Shortlist. Start with gap_special and gap_sparse respectively. Both use count_gap_sharp. See [the weighted hypothesis](statements/SplitSpecial.lean), [the tail hypothesis](statements/TameData.lean) and [the interval argument](statements/NearWindow.lean). The reading copies match the corresponding files in LeanSources.zip, which contains the full import closure. Extract the ZIP to browse the remaining modules.

Scott Leibrand. OpenAI Codex generated the mathematical arguments, exposition and Lean proofs.
