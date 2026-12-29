# Sharp residual density after removing moduli with large prime factors

Start with a finite family of congruence classes covering every integer. Remove every class whose modulus has a prime factor at least y. How much of a full period can become uncovered?

Write U(y) for the supremum of this fraction over covers with distinct moduli greater than one. Then

    −log U(y) / (log y · log log y) → 1/log 2.

The same limit holds for minimal covers. The proof bounds what each new prime can cover by a high moment. In the matching examples, a product of k small primes supplies 2ᵏ different divisors. Each can be paired with the final prime to give a different modulus covering one of the remaining phases.

Allowing at most floor(q^β) classes per modulus with largest prime factor q changes the limit to (1−β)/log 2 for 0 ≤ β < 1. At β ≥ 1 the supremum is 1. All logarithms are natural. The [written derivation](Smooth.md) first removes factors strictly above y. The Lean statements use the convention above, a one-unit change of cutoff for integer y.

The [size estimate](Size.md) instead removes all moduli above a given size. It is an upper bound. The sharp examples for the prime-factor cutoff use unrestricted moduli and do not settle the size question or the existence of covers satisfying the arithmetic constraints of Erdős 11 or 273.

## Reproduction

Run with Python 3 and elan in this folder.

```sh
sha256sum -c SHA256SUMS
lake exe cache get
lake env python3 replay.py
```

[Combined replay](Replay.txt) · [Distinct case](lean/SmoothOptimal.lean) · [Repetitions](lean/SmoothTransition.lean) · [Size estimate](lean/SmoothSize.lean)

The Lean construction uses Chebyshev’s bound and Bertrand’s postulate. The shorter written calculation uses the prime number theorem. The last change of variables in the size estimate is a written deduction.

Scott Leibrand. OpenAI Codex generated the mathematical arguments, exposition and Lean proofs. [Apache 2.0](LICENSE).
