# Converting a cutoff on prime factors into a cutoff on size

Assume a finite cover. Let V(z) be the fraction of a full period that the classes with moduli ≤ z miss. For two integers y ≥ 2 and z ≥ 1, set aside all rows with any prime factor ≥ y. The gap using only the other rows is R(y−1) in [the large prime result](Smooth.md).

A position counted in V(z) either survives those same rows or is hit by a row larger than z with all prime factors below y. Thus
```
    V(z) ≤ R(y−1) + M exp(4 y^s (4+8 log(2 log y)) − s log z),      (3)
```
where 0 ≤ s ≤ 1/2 and M bounds the multiplicity of each larger-than-z modulus composed solely of primes < y.

Indeed, let P be the set of positive integers whose prime factors are < y. A class of modulus d has density 1/d. The sum over these additional moduli is at most
```
    M z^(−s) ∑_{d in P} d^(s−1)
       = M z^(−s) ∏_{p<y} (1 − p^(s−1))^(−1).
```
Since p^(s−1) ≤ 1/√2 < 3/4 the logarithmic cost is at most 4 p^(s−1) ≤ 4 y^s/p per prime. Apply the reciprocal estimate in the preceding note.

[Lean](lean/SmoothFinite.lean) checks (3) with the finite estimate (2) substituted for R(y−1). The full-period count, the large-prime bound and the product over small primes are all included. This is a sufficient test to exclude a cover if the actual gap always exceeds the bound. A small gap alone does not prove a cover exists.

## Uniform asymptotic

Let c,A > 0 satisfy c < A and c log 2 < 1. For every sufficiently large y and every positive integer z with log z ≥ A (log y)^2, any finite distinct covering satisfies
```
    V(z) ≤ 2 exp(−c log y log log y).                            (4)
```
Even if periods can repeat, the same holds provided the large-prime cap in the preceding note has exponent β with c log 2 + β < 1 and M ≤ y for the other omitted moduli in (3). Earlier multiplicities at periods ≤ z with no prime factor ≥ y are unrestricted.

For the proof, choose r strictly between c/A and 1. Put s = r log log y / log y, so 0 < s < 1/2 eventually. Then 4 y^s (4 + 8 log(2 log y)) = o(log y), while s log z ≥ r A log y log log y. The second term of (3) alone is therefore at most the right side of (4) divided by two. Use the large prime estimate for the first term. [SmoothSize](lean/SmoothSize.lean) checks this through the two uniform conclusions. It is possible to choose the parameters independently of the number and sizes of the moduli in the cover.

In particular, for every fixed b < 1/(2√(log 2)) and all sufficiently large z, any finite distinct cover must satisfy
```
    V(z) ≤ exp(−b √(log z) log log z).
```
For b > 0 take A=1/log 2, c sufficiently close to A from below and y=floor(exp(√(log z / A))). This last reparameterization is written work. The matching example in the large-prime theorem concerns R(y), and does not show the best possible bound for V(z). The eventual cutoff obtained by this route can be very large. The finite formulas are the relevant ones for numerical work.

[Clean 46-file replay](SizeReplay.txt) through both size bounds, including their analytic estimates.
