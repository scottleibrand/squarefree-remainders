# Summatory divisor estimates in Lean

These modules formalize classical tools for studying averages of divisor functions. They use real cutoffs and count positive integers through the floor of the cutoff.

* [LogSum](LogSum.lean) rewrites a summatory Dirichlet convolution as a sum of smaller counts. For any natural k and x ≥ 1 it bounds the error in replacing the sum of logᵏ(x/n)/n by logᵏ⁺¹(x)/(k+1) by logᵏ(x).
* [Four](Four.lean) applies that estimate to D₄(x), the number of ordered quadruples of positive integers with product at most x. For x ≥ 1 the absolute difference between D₄(x) and x log³(x)/6 is at most (7/2)x(1+log x)². See `DivisorMean.four_error` and `DivisorMean.four_limit`.

* [SquareLift](SquareLift.lean) proves that τ(n)² is the Dirichlet convolution of the fourfold divisor function with the Möbius function supported on squares.
* [DivisorAsymptotic](DivisorAsymptotic.lean) gives a summable bound for the scaled series and proves convergence. [MainTerm](MainTerm.lean) uses the Basel sum and the Möbius Dirichlet series to prove that ∑_{1≤n≤x} τ(n)² divided by x log³(x) tends to 1/π². Here τ counts positive divisors and the limit is over real x. See `DivisorMean.squared_divisor_limit`.

## Replay

Use Lean 4.35.0 and a built Mathlib checkout at 56a005855ea17e0b0958f73ec801ae140b0a1679. Run `lake env bash /absolute/path/to/lean/divisor-mean/check.sh` from its project. The script builds in a temporary directory and lists axiom dependencies.

OpenAI Codex wrote the proofs and text under Scott Leibrand's direction. Apache 2.0 under the repository license. No novelty claim.
