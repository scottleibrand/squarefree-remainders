# Several subtractions, one addition

The direct arithmetic proof below uses [OpenAI, Theorem B, sharp higher abc](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Vojta/Unbounded/SharpHigherAbc.lean). We give a Lean deduction from its statement. This avoids a separate application of the general geometric theorem for the claims about powers of two. The upstream proof is external to this project.

## What happens at 29?

We have 29 = 2 + 27 and 29 = 4 + 25. Multiply the first equation by 29. Use the second to replace the 29 next to 27. This gives

    29² = 2 × 29 + 27 × 4 + 27 × 25 = 58 + 108 + 675.

The last piece is 675/841 of the total. No factor of 29 cancels. The whole addition only uses the primes 2, 3, 5 and 29. Their product is 870. Both tries failed, yet the prime product still happens to cover the size 841. No contradiction arises here.

Each extra subtraction multiplies the total by 29. The prime 29 has already been counted. If a new remainder contains a large square, the product of its different primes can be much smaller than the remainder. The theorem makes it impossible to keep losing a fixed proportion of the digit count this way across arbitrarily many available choices.

## Result

Fix B and δ>0. Suppose n>1, and take any set of distinct positive shifts a<n coprime to n. Suppose the product of **all different primes** occurring in the shifts is at most nᴮ. Then only O(B,δ) shifts can have

    rad(n−a) ≤ n^(1−δ).

Here O(B,δ) denotes some constant depending only on B and δ. In particular for every odd n, among **all** legal shifts 1,2,4,8,… the number with u² dividing n−a for some integer u≥n^δ is bounded by a constant depending only on δ. Indeed rad(u²v) ≤ uv. The shifts only use the prime 2, so B=1 suffices.

No explicit useful constant is supplied by this argument. With δ fixed, the share of tries that can fail this way goes to zero as n tends to infinity. Letting δ decrease with n requires new control of the constants.

## Proof

Choose ε=δ/4. Choose a positive integer k so that

    (1 + ε)(1 + B) + 1 < k δ/2.

The only external input needed is the following consequence of Theorem B. There are a nonzero rational polynomial P in k+1 variables and a constant C such that for any positive rational pieces y₁,…,yₖ₊₁ with sum s, outside P(y)=0,

    log d ≤ (1 + ε) ∑_{p∈S} log p + C.                                  (1)

Here d is the reduced denominator of yₖ₊₁/s, and S is any prime set supporting the numerators and denominators of all ratios yᵢ/s.

To see this, apply Theorem B with k+1 positive terms and one negative term −s. Both fields are ℚ, the degree bound and the cost parameter are 1. The additive terms are fixed. The projective logarithmic height is at least the height of the last two terms, hence at least log d. At every prime outside S the valuations of all terms agree. Rational primes have a single prime ideal of norm p. This proves (1) with the same exceptional polynomial. These steps are included in the Lean proof.

Suppose there are many bad shifts. Choose k of them with possible repetition and write xᵢ=aᵢ/n. Start with s and break off x₁ of the total, then x₂ of the remainder, and so on. Keep the last remainder as the final piece. Thus

    yᵢ/s = xᵢ ∏_{j<i}(1−xⱼ),             yₖ₊₁/s = ∏_{j≤k}(1−xⱼ).

The denominator in (1) is exactly nᵏ since each n−aᵢ is coprime to n. The cost of the union S is at most

    log n + B log n + k(1−δ) log n.

We may avoid the exceptional equation. The substitution (s,x₁,…,xₖ) ↦ y is polynomial and reaches every positive rational tuple. Recover s as its sum and each xᵢ by dividing its piece by the current remainder. The substituted polynomial is therefore nonzero. Call its total degree D. If there are more than D bad shifts, independently select each xᵢ and s from the ratios a/n of those shifts. A nonzero polynomial of degree D cannot vanish on this full grid.

Substitution into (1) gives

    k log n ≤ (1+ε)(1+B+k(1−δ)) log n + C.

By choice of k and ε this forces log n ≤ C. Thus either there are at most D bad shifts or n ≤ exp C, in which case even the total number of possible shifts is bounded. Both D and C are independent of n.

## What is formally checked?

[PackSource](statements/PackSource.lean) incorporates definitions and the precise proposition from the pinned [solution files](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Vojta/Unbounded/HigherAbc/HeightInequality.lean), with [Apache 2.0 license](OpenAI-LICENSE.txt). It introduces no axiom. [PackApply](statements/PackApply.lean), [PackProject](statements/PackProject.lean) and [PackRadical](statements/PackRadical.lean) prove (1) from that proposition. [PackEscape](statements/PackEscape.lean) checks the grid. [PackHeight](statements/PackHeight.lean) checks the denominator. [PackCount](statements/PackCount.lean) concludes the proof.

[PackAnswers](statements/PackAnswers.lean) gives the implications from Theorem B through the individual square bound and both counting results, including the extra positive-residual hypothesis for the half exponent. The common input of the two counting arguments is now simply `Defect.SquareCap`. The original [geometric route](Grid.md) gives the same input via `Defect.HeightInput.cap`. The unconditional implications in [Repair](README.md) use neither.

The upstream proof targets Lean 4.34.1. Our downstream check targets Mathlib 4.35.0. They have not been compiled together. The parameter `thm : Pack.Source.SharpHigherAbc` is explicit and the downstream implications use only the standard Lean axioms. The existence of the upstream formalization and the verification of its applications are separate pieces of evidence.



Related work includes [Goel §6](https://doi.org/10.5281/zenodo.25148806) and [Qiu Proposition 5.2](https://doi.org/10.5281/zenodo.25202121) on common prime support, as discussed in [the comparison](Grid.md). The new proof concerns a common denominator, for which the last piece retains the full product height.
