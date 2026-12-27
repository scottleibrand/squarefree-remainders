# What happens on the class that witnesses a hit?

Second window estimate. [First estimate and random digit construction](Digit-windows.md). Natural logarithms except for bit costs.

## Main claim

Let C₁,…,C_m be congruence classes of moduli d_i ≤ z, z ≥ 3. Remove exact duplicates. Let F be the indicator of their union and N the number that hit. Write P for period average and I for average on **any** r consecutive integers. Put S₁ = P N and S₂ = P N².

* If S₁ ≤ (log z)^B and log r ≥ C(A,B) log z log log z, then I F ≤ P F + O_{A,B}((log z)^(−A)).
* If S₂ ≤ (log z)^B under the same length requirement, the estimate holds in both directions.

Here A and B are fixed positive constants. For one class per modulus, S₁ ≤ 1 + log z and S₂ ≪ (1+log z)³. Indeed the density of a pair intersection is at most gcd(d,e)/(de). Sum over every common divisor g as an upper bound for the gcd, then over d/g and e/g. The same result permits any fixed power of log z as the maximum multiplicity. The **one-sided** bound also permits very high multiplicities and any dependence, as long as S₁ is controlled.

The new ingredient is to estimate the error of a Fourier approximation **within every class of modulus up to z² at once**. This avoids paying a factor of m for a union of m rare events.

## 1. Periodic Fourier cutoff with a gradual transition

For an integer d give each prime p the weight w(p) = ceil(log₂ p) and let b(d) = ∑_{p^j ∥ d} j w(p). This is completely additive and log₂ d ≤ b(d) ≤ 2 log₂ d. Put W = ceil(2 log₂ z), M = 2W. By the [digit argument](Digit-windows.md), any congruence union f with moduli ≤ z has squared Fourier mass at b(d) > t bounded by

    C exp(−c t/W),                                                    (1)

where d denotes the reduced denominator and C,c > 0 are absolute. To see the weighted version directly, use |B(d)| = b(d) in the complement-pairing argument of the first note, taking k = floor(t/2). This remains true after substituting a+qn for n, since each class becomes empty or a class of modulus at most its old modulus. Translating before the substitution costs nothing.

Fix an integer T ≥ M. Let Z_j, 1 ≤ j ≤ M, be independent uniform integers from 0 to L_j−1, with L_j = ceil(8M/j). Define

    R(t) = Pr[t > T + ∑ Z_j].

Then 0 ≤ R ≤ 1, it vanishes at t ≤ T and is 1 for t > T + O(M log M). For any positive integer steps h₁,…,h_k with k ≤ M, the successive differences satisfy

    ||Δ_{h₁}⋯Δ_{h_k} R||∞ ≤ k! ∏ h_i / (4M)^k.                      (2)

Indeed the increment of an average over L consecutive integers is bounded by 2h/L times the sup norm, by canceling all but the endpoints. Apply the k differences to k different averaging factors, which commute. The case k = 0 uses 1.

Let P_f retain each frequency of f with multiplier 1 − R(b(d)), and set E_f = f − P_f. Thus P_f is a real polynomial with denominator bound H = 2^{T+O(M log M)} and total absolute coefficient sum at most H².

## 2. Uniform conditional mean square

For any class a modulo q, 1 ≤ q ≤ z², we claim

    ||E_f(a+qn)||₂ ≤ 2 √C exp(−c (T−M)/(2W)),                       (3)

where the norm is over the full n-period. The case q = 1 includes the global approximation. The essential point is the absence of a factor growing with q.

Let D be a period of f divisible by q, enlarging it if necessary. Split the frequencies of f into groups indexed by g = gcd(d,q). On restriction to a+qn the denominator becomes exactly s = d/g. The error multiplier is R(b(s)+b(g)). Terms with equal restricted frequency may add with either sign.

For u dividing q let A_u be the sum of original frequencies with gcd(d,q) dividing u. It is an average of translates of f. To see this, form D_u from D by cutting the exponent of p to v_p(u) whenever v_p(u) < v_p(q), leaving every other exponent unchanged. Averaging f under shifts by multiples of D_u modulo D retains exactly d dividing D_u. This is the stated gcd condition.

By Möbius inversion the original group at g equals ∑_{u|g} μ(g/u) A_u. After restriction, collect the terms with a common u. The multiplier on A_u(a+qn) at denominator s is

    β_u(s) = ∑_{g : u|g|q} μ(g/u) R(b(s)+b(g)).

This is a mixed difference, up to sign, with one step w(p) for every distinct prime p dividing q/u, evaluated at b(s) + b(u). The inversion is a linear identity of functions before restriction. The multiplier for a given g is applied after restriction, so coincidences of frequencies cause no problem.

All β_u vanish at b(s) ≤ T−M since b(q) ≤ M. Furthermore

    ∑_{u|q} sup_s |β_u(s)| ≤ ∑_{k=0}^M (b(q)/(4M))^k ≤ 2.             (4)

Indeed, for a fixed set of k primes where the exponent in u falls short, there are ∏ v_p(q) choices. Use (2), then bound k! times the elementary symmetric sum of the numbers v_p(q) w(p) by their sum to the kth power. These are bounds on the individual suprema.

Apply (1) on the progression to each translate forming A_u. The L² norm above the threshold T−M of their average is bounded by the same square root by the triangle inequality. Multiplication by β_u costs at most its supremum, by Parseval. Sum over u using (4) to prove (3).

## 3. The interval

Use the [two comparison polynomials](Digit-windows.md) with P_i the smooth approximation of the union through i and ε = (log z)^(−A). Write η for the right side of (3). For the upper bound,

    P[∑ C_i(1−P_m)²] ≤ S₁ η²,

since the true F equals 1 on each C_i. The other term has mean at most (1+ε)P F by Parseval, since the multiplier is in [0,1]. For the lower bound expand the mean square of ∑ C_i E_{f_{i−1}}. On each nonempty intersection C_i ∩ C_j use Cauchy–Schwarz and (3) for its modulus lcm(d_i,d_j) ≤ z². Its absolute contribution is at most its density times η². Their sum is at most S₂ η².

Take T a sufficiently large constant times W log W, so η is as small a negative power of log z as required. The interval discrepancy of either polynomial is O((1+1/ε)(1+m)²H⁸/r) as before. Since m ≤ z² and log H = O_{A,B}(log z log log z), the claimed length suffices.

## 4. Why one direction suffices for Erdős 11

With Towell's notation, suppose

    T₀(z) = ∑_{p : d_p > z} 1/d_p = o(1/(log z log log z)).

This implies S₁ is bounded uniformly. Take log z = c log r / log log r with a small fixed c and take A = 3. Any pattern on the primes with d_p ≤ z leaves at least ρ r − o(r/log r) sites in the window by the upper bound on coverage. Conversely the minimum period residual is ≤ ρ + T₀(z). The rotation argument (average the number of misses over all translates of the period) places a pattern with at most (ρ + T₀(z)) r survivors in the window, regardless of how long the common period is.

We still have z² = r^o(1), r T₀(z) = o(r/log r), and r T₀(√r) = o(r/log r). Thus all uses of the stronger assumption in [Towell, Theorem 6, pp. 11–14](https://doi.org/10.5281/zenodo.25440462) can be replaced as in the last section of [the first estimate](Digit-windows.md). For the upper probability estimate take the smallest survivor count, as in Towell’s ratio argument. For the lower estimate use a translate of a period minimizer with no more than the average number of survivors. The uniform lower estimate applies to both choices. In the generating function the number of deletions with orders up to √r is O(√r) by summability, and above √r through r it is at most r T₀(√r). Each costs O(log r), giving o(r) in total. Thus the two-term conclusions hold in the same parameter ranges under the weaker tail condition. No proof of this condition for actual Wieferich primes is known here.

The interval estimate also applies unconditionally to the distinct shifted-prime moduli in Erdős 273. Its error is additive. If the remaining fraction is much smaller than the error allowance, a nonempty residual in the period can still disappear in an individual window.

## Checks

The [independent arithmetic test](conditional_test.py) represents each exact denominator by subtracting its smaller-divisor averages. It compares the two sides of the restriction identity for arbitrary signed data and signed multipliers, including repeated prime factors and all choices of q dividing each tested period. The [log](conditional_test.txt) contains 31,702 exact comparisons. This finite test exercises the identity on the sampled data.

## 5. Optimal coverage with unbounded repetitions

Fix **any** finite list of moduli up to z, allowing arbitrarily many occurrences. Give each occurrence an independently selectable residue. Let λ be the minimum fraction left in a period, and u(r) the minimum fraction left in r consecutive positions. The minima need not have the same optimizer. Then for every fixed A > 0,

    λ − O_A((log z)^(−A)) ≤ u(r) ≤ λ
    whenever log r ≥ C_A log z log log z.

The upper bound follows by translating a periodic minimizer. For the lower bound use the sum S of the reciprocal moduli with repetitions. If S ≤ (A+1) log log z, the one-sided estimate in §3 applies to every placement since removal of duplicates can only reduce S. Otherwise independent random residues give λ ≤ ∏(1−1/d_i) ≤ exp(−S) < (log z)^(−A−1). In that case nonnegativity suffices. This last argument needs each occurrence to be free to choose a residue. It does not give the same accuracy for an arbitrary fixed placement with uncontrolled S.

In particular, if λ ≥ (log z)^(−B), every interval of z^{C_B log log z} consecutive integers has a survivor for **every** placement. The cruder [first estimate](Digit-windows.md) gives length exp(C_B log² z) even when λ ≥ z^(−B). These are asymptotic length guarantees. No explicit constants for short numerical searches are inferred here.

## Lean boundary

[DigitEnvelope](lean/DigitEnvelope.lean) verifies the pointwise comparison of polynomials. [DigitBudget](lean/DigitBudget.lean), [DigitSmooth](lean/DigitSmooth.lean) and [DigitPrice](lean/DigitPrice.lean) check the mixed-difference bound and total cost on the abstract weighted slots. [Replay](Replay.txt). The passage between residue classes and those slots, the Fourier analytic input, and §§3–5 as complete statements are still written arguments.
