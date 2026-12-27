# Short windows for arbitrary congruence unions

Research note. The application is to repeating obstructions in Erdős 11. The statement applies to general covering problems.

## Result

Let U be any union of congruence classes of moduli at most z ≥ 2, with repetitions of moduli allowed. Write P(U) for its fraction in a complete period. For every fixed A > 0 there exists c_A > 0 such that if

    log z ≤ c_A √(log r),

then on **every** interval I of r consecutive integers

    | |U ∩ I|/r − P(U) | ≤ O_A(z^(−A)).

[Alexander Richard Towell, Lemma 7, pp. 11–13](https://doi.org/10.5281/zenodo.25440462) gives the same assertion with exponent 1/3 in place of 1/2. He uses limited independence of Boolean bits and Bazzi's theorem. We instead assign costs to the consecutive digits of each prime power and transfer the spectral concentration of Boolean formulas directly to the denominators of the ordinary Fourier frequencies. We then use an elementary polynomial comparison in the spirit of the Bazzi–Razborov approach.

### What information does a test actually read?

A test modulo 9 reads two digits in base 3, starting with the units digit. A test modulo 3 reads only the first of those digits. A test modulo 15 reads one digit in base 3 and one in base 5. The cost will be close to the logarithm of the modulus even when much larger powers of the same primes occur elsewhere.

## 1. Exact random tables

Remove duplicate classes and write m ≤ z² for their number. Let D be the least common multiple of the moduli, and write f for the indicator on the cyclic group of order D. A uniform input is a list of independent uniform base-p digits, one list for each p dividing D, by the Chinese remainder theorem.

For each p use w_p = ceil(log₂ p) fresh fair bits per digit. For each j from 1 through v_p(D), put an independent uniform base-p digit at each possible **prefix** of length j w_p in the p-list of bits. Use independent tables across all levels and primes. For a fixed string b of all the bits, read the digit at its prefix on every level j. These digits determine X(b) modulo D. Each X(b) is uniform over tables.

For d dividing D, let B(d) be the union over p of the first v_p(d) w_p bits in the p-list. Then

    log₂ d ≤ |B(d)| ≤ 2 log₂ d.

For each fixed table, g(b) = f(X(b)) is a disjunction of conjunctions of width at most W = ceil(2 log₂ z). Indeed each class modulo d depends only on B(d), so list the assignments to these bits that make the class true. There is no rounding of probabilities to a binary grid.

## 2. What a pair of strings reveals

Write a_h = |f̂(h)|² for normalized additive Fourier coefficients on the period and d_h = D/gcd(h,D) for their reduced denominators, including d₀ = 1. Then

    E_tables g(b)g(b') = ∑_h a_h 1{b and b' agree on B(d_h)}.             (1)

For a given p the two outputs share exactly the random digits up to the last complete block common to their prefixes. Let j_p be that number of blocks and M = ∏ p^j_p. Their later random entries are independent, even if later bit blocks agree, because their prefixes then differ. Two distinct independent digits may of course have equal values. The joint law is that of two independent lifts of a common uniform residue modulo M. Averaging f over a fiber modulo M retains exactly the frequencies with d_h dividing M. Parseval gives (1).

Let R be a subset of the bit positions. Apply the normalized Walsh transform in each of b,b' at R to (1). Prefix equality on a set B has expansion

    1{b|B = b'|B} = 2^(−|B|) ∑_{R ⊆ B} χ_R(b) χ_R(b'),

where χ_R is the product of the signs of the bits in R. Hence

    E_tables |ĝ(R)|² = ∑_{h : R ⊆ B(d_h)} a_h 2^(−|B(d_h)|).

Every denominator spreads its energy over the subsets of its own prefix. When |B| > 2k at least half its subsets have size > k by pairing complements. Consequently

    ∑_{d_h > 2^(2k)} a_h ≤ 2 E_tables ∑_{|R| > k} |ĝ(R)|².             (2)

The external input is the standard Fourier concentration bound for width-W DNF formulas, e.g. [Lecomte and Tan, Fact 6](https://arxiv.org/abs/2109.04525), from Håstad's switching lemma. For 0 < δ < 1/2, taking k = ceil(C W log₂(1/δ)) bounds the Boolean tail by δ for each table. The term count plays no role in this estimate. Thus discarding the additive frequencies with denominator above H = 2^(2k) leaves a real polynomial P with full-period mean square error ≤ 2δ. Here and below a polynomial is a finite trigonometric sum on the integers. Retained coefficients have absolute value at most 1 and their number is at most H², since for each denominator d there are at most d possible numerators. The same conclusion holds for every subunion with the same H.

## 3. Turn mean square into a pointwise comparison

Write C_i for each class indicator and f_i for the union through i, with f_0 = 0. Let P_i be its truncated polynomial, and P = P_m. For a positive parameter ε < 1 put

    Q = ∑_i C_i (1 − P_{i−1}),
    lower = 2Q − Q²,
    upper = (1+ε) P² + (1+1/ε) ∑_i C_i (1−P)².

Pointwise lower ≤ f ≤ upper. Outside the union Q vanishes. Inside, 2Q − Q² ≤ 1, and the upper estimate follows from (1+ε)t² + (1+1/ε)(1−t)² ≥ 1. These inequalities hold regardless of the signs or sizes of the truncated polynomials.

Use the first class that hits to write f = ∑ C_i (1−f_{i−1}). By Cauchy, E(f−Q)² ≤ 2m²δ, where E denotes a period average. Also f−lower = (f−Q)² everywhere. Orthogonal projection gives E P² ≤ E f, and E C_i(1−P)² ≤ E(f−P)² ≤ 2δ. Thus the upper mean exceeds E f by at most ε + 2(1+1/ε)mδ.

Each C_i has an exact Fourier expansion with total absolute coefficient sum 1 and denominators ≤ z. Take H ≥ z. The polynomials in the comparison have total absolute coefficient sum O((1+1/ε)(1+m)² H⁴) and each term has denominator at most H⁴. Indeed Q has coefficient sum at most m(1+H²) and denominator bound H². Each nonconstant reduced frequency of denominator d has mean on I bounded by d/r in absolute value from a geometric sum. Hence the total interval error for either polynomial is

    O((1+1/ε)(1+m)² H⁸/r).

Take ε = z^(−A−1), δ = z^(−2A−10). The mean errors are O(z^(−A)). As log H = O_A((log z)²), choosing c_A sufficiently small gives the claimed bound. The empty union is immediate.

## 4. Consequence for the one-power problem

Write d_p = ord_{p²}(2), ρ for the infimum of the uncovered fraction over all finite assignments of phases, and T(z) = ∑_{d_p>z} 1/d_p over odd primes. In [Towell's Theorem 6](https://doi.org/10.5281/zenodo.25440462) the tail hypothesis is T(z) = o((log z)^(−3)). The new estimate allows the weaker hypothesis

    T(z) = o((log z)^(−2)).

Indeed, set z = exp(c √(log r)) with c sufficiently small. The error from the window lemma and the reciprocal tail are both o(1/log r). The logarithmic cost of all rows of period ≤ z is O(z²) = r^o(1), by grouping the prime squares dividing 2^j − 1 for j ≤ z. These are the same three inputs to the small-order reduction. In particular even when ρ = 0, the minimum number of distinct primes needed to leave at most floor(λr) holes is

    (ρ−λ)_+ r + o(r/log r).

For the lower bound, every initial pattern leaves at least ρr − O(r/z) holes. Every further prime covers at most 1 + r/d_p sites. For the upper bound, an optimal small-order pattern leaves at most (ρ + T(z) + O(1/z))r holes. Assign one fresh prime per extra hole. A change by o(r/log r) positions costs o(r) in log modulus. In Towell's density calculation on p. 14, the other appearance of (T) is the deletion of primes above r with d_p ≤ r from the generating function. At most O(√r) have d_p ≤ √r by summability. The remaining count is at most r T(√r) = o(r/(log r)²). Each changes either logarithmic sum by O(log r), hence both changes are o(r). The term ceil(r T(z)) in the upper bound on that page is still o(r/log r). Thus this weakening leaves the uses of (T) in the finer probability expansion intact. This checks the substitutions into Towell’s argument. His full theorem is not formalized here.

This does not prove the tail hypothesis for actual primes. It improves the transfer from repeating patterns to finite runs. The full range where large primes can appear just once is still outside this argument.

## Lean status

[DigitWalsh](lean/DigitWalsh.lean), [DigitSpread](lean/DigitSpread.lean) and [DigitTail](lean/DigitTail.lean) check the identity and inequality from (1) to (2) for arbitrary finite tables and nonnegative masses. The prefix-table realization, cyclic Fourier analysis, external width bound, polynomial comparison and asymptotic use are written arguments here.
