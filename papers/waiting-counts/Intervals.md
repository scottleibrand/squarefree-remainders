# Counts near the periodic threshold in short intervals

A try on n subtracts one power of two, leaving a positive remainder. Success means that remainder is squarefree. As in the [count-gap note](https://scottleibrand.github.io/squarefree-remainders/exception-gap/), let ρ denote the infimum of the fraction of positive exponents left uncovered by any finite family of odd prime squares. A square p² may cover one residue class modulo ord(2 mod p²). The project calls this number θ.

**Theorem, with the external [height input](Grid.md).** Fix κ>0, a<ρ and ε>0. In every interval of R consecutive positive integers through X, all but

    O_{κ,a,ε}(√R · X^ε)

of the odd inputs n have more than aL successes for **every** prefix 2¹,…,2ᴸ satisfying L≥κ log X and 2ᴸ<n. The constants do not depend on the position of the interval. No union bound over the prefixes is needed.

**Corollary.** If ρ>0, the number of exceptions to Erdős 11 in every such interval is O_ε(√R · X^ε). This includes the original convention in which 2⁰ may be subtracted. In particular E(X)≪_ε X^(1/2+ε). In intervals of length R≥X^δ one may write O_{δ,ε}(R^(1/2+ε)) by decreasing the initial ε. Neither the positivity of ρ nor a bound on the last exception follows.

## 1. A counting lemma independent of heights

Fix 0<η≤1/2, τ,C>0. Give each prime p≤X^η up to C log X residues modulo p². Call p active for n if n lies in one of these residues. For all sufficiently large X, the count in any interval of length 1≤R≤X of integers with at least τ log X distinct active primes is at most

    √R · X^(3η).                                                            (4)

The checked version uses the residues of a common list of shifts S. The same counting proof works for separate lists. Here is the whole argument.

Put σ=1+η and discard primes through K, where log K≥1/τ and ∑_{p>K}p^(−σ)≤η/C. Since K is fixed, at least (τ/2) log X active primes remain at each input being counted once X is large. Their product is at least √X. Select just enough that their product m first reaches √R. Then √R≤m≤X^η√R. The case R=1 permits the empty selection.

For a fixed subset U of primes and one choice of residue per prime, at most one n in the interval realizes them all. Two solutions differ by a multiple of m²≥R. Summing over all possible U gives, with W=|S| and Z=X^η√R,

    count ≤ ∑_{m≤Z} W^|U| ≤ Z^σ ∏_{K<p≤X^η} (1+W/p^σ)
          ≤ Z^σ exp(W η/C) ≤ √R · X^(3η).

Here m is the product of U. Before dropping the lower cutoff on m the first sum is over the selected subsets only. The last step uses R≤X and η≤1/2. See [DefectLabels](statements/DefectLabels.lean), [DefectStop](statements/DefectStop.lean), [DefectTilt](statements/DefectTilt.lean), [DefectLocal](statements/DefectLocal.lean), [DefectCrowd](statements/DefectCrowd.lean) and [DefectCount](statements/DefectCount.lean). The formal estimate (4) is unconditional.

## 2. Why a poor result activates enough primes

Choose b strictly between a and ρ. The earlier [uniform envelope lemma](statements/CoverTail.lean) says that for all sufficiently large L, every finite set P of odd primes and every n satisfy

    (tries surviving P in the first L) + |P| ≥ bL.                            (5)

This uniformity lets P depend on the input. Put H=floor(log₂ X). Take P to be **all** odd primes up to X^η hitting at least one of the first H positions modulo p². These extra positions need not even be legal at n. Use the list S={2¹,…,2ᴴ} in (4).

Suppose n≤X is odd with at most aL successes on one of the allowed prefixes. An unsuccessful position still surviving P has a witness p>X^η≥n^η. The height argument bounds all such positions by D(η). By (5),

    |P| ≥ (b−a)L − D(η) ≥ ((b−a)κ/2) log X

for all sufficiently large X. Now apply (4) once for this S, taking η≤ε/3. This proves the theorem. See [DefectLoss](statements/DefectLoss.lean), [DefectNeed](statements/DefectNeed.lean) and [DefectPrefixes](statements/DefectPrefixes.lean), theorem `Defect.prefixes`.

## 3. Include the original convention

Under ρ>0 take a=0, κ=η/2. Every exception n>X^η qualifies with L=floor(κ log X)+1 once X is large. Every smaller n together costs at most X^η. This gives the stated local and global bounds. See [DefectException](statements/DefectException.lean), [DefectInterval](statements/DefectInterval.lean) and [DefectGlobal](statements/DefectGlobal.lean), entry points `Defect.interval` and `Defect.half`.

## Scope

The earlier [5/8 result](https://scottleibrand.github.io/squarefree-remainders/erdos-transfer/) uses no height input and covers additional experiments. The present estimate concerns poor success fractions in long runs. It is not a total variation estimate for every score on prime labels or an estimate for arbitrary pairs of squarefree shifts. The proof tolerates a bounded number of lost tries per input. An arbitrary score may change completely at a single lost try.

This improves an exponent in a count, while still allowing infinitely many exceptional integers. The interval factor is important for the [opposite implication](https://scottleibrand.github.io/squarefree-remainders/exception-gap/), where, under an additional order hypothesis, an infimum of zero forces many exceptions inside every interval of polynomial length.



## Related results

[Towell, after Theorem 5](https://doi.org/10.5281/zenodo.25440461) obtains an exponent 423/709 plus slack under positivity for a sufficiently small success threshold. The [earlier simultaneous result](https://scottleibrand.github.io/squarefree-remainders/erdos-transfer/) is valid for every fixed threshold below ρ with exponent 5/8 plus slack and without the external height input. The [36/65 estimate](https://doi.org/10.5281/zenodo.25403887) for squarefree pairs addresses the error about an asymptotic main term with two shifts. It does not supply this variable-length result.
