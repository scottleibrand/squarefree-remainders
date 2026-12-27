# How many gaps can large primes finish?

Natural logarithms. This asks about the **prime factors of the periods**, which need not be the primes whose squares spoil the subtractions in Erdős 11.

Take any finite covering system of distinct moduli. Remove every row whose modulus has a prime factor > y. Let R(y) be the uncovered fraction, and let U(y) be its supremum over all such covering systems. Even though the removed rows can have arbitrarily large total reciprocal weight, we get
```
    log U(y) = −(1/log 2 + o(1)) log y log log y.                (1)
```
The exponent cannot be improved to first order. We can require the system attaining the lower estimate to be minimal. This result describes the total work left for moduli with a large prime factor. It puts no cap on the number of moduli that may be involved.

## A finite inequality

At a prime q put
```
    D_p(k) = 1 + 2 ∑_{a≥1} ((a+1)^k − a^k) / p^a.
```
For any integer k ≥ 1,
```
    R(y) ≤ ∑_{q>y} (2/(q−1))^k ∏_{p<q} D_p(k),                (2)
```
where p and q are prime. It suffices to sum over q which occur as the largest prime factor of some modulus. One can use a different k at each q. Replace 2 in D_p by 1 for p ≤ y. With repeated moduli, include an additional factor m_q^k in the summand for q, where m_q bounds the multiplicities **at that layer only**. This last extension concerns the number of times a modulus can be used, irrespective of the number of moduli used in the layer.

Use uniform independent prime-power coordinates through y. Process the larger primes q in order. At each earlier point x draw the q coordinate uniformly among the choices avoiding the current rows if at least half the choices are safe. Otherwise discard that point's mass. This gives subprobability measures. Old marginals never increase. Conditional densities on each retained fibre are bounded by twice uniform. The mass originally missing the smooth rows is R(y). All of it must be discarded by the last step, by CRT and the covering hypothesis.

At step q, replace the fraction hit by its union bound
```
    A(x) = ∑_{d=q^a b} q^(−a) 1{x agrees with the row on b}.
```
Here a ≥ 1 and all prime factors of b are < q. Discarded mass is at most the integral of (2A)^k. Expand into ordered k-tuples of rows. At each p < q the simultaneous restrictions are inconsistent or impose one class to depth the maximum of the k valuations. If that maximum is a > 0 their cost in probability is at most 2/p^a. This bound multiplies over p by successive conditioning, starting with the last coordinate. There are (a+1)^k − a^k choices for the valuations with that maximum. The new coordinate gives the geometric sum (∑_{a≥1} q^(−a))^k. Unique factorization allows us to sum over the full grid of valuations, using multiplicity at most m_q^k. This gives (2).

This is the high moment argument of [Balister, Bollobás, Morris, Sahasrabudhe and Tiba](https://arxiv.org/abs/1811.03547), especially Lemma 3.6, applied with a growing moment and with the full early residual retained. See also the divisor comparison in [Dai, Li, Li and Yi](https://arxiv.org/abs/2611.15110), §2.2.

## Bounding the product

For p > 2^(k+1), the inequality a+1 ≤ 2^a gives log D_p(k) ≤ 4·2^k/p by a geometric series. For every p ≥ 2,
```
    D_p(k) ≤ 2 ∑_{a≥0} (a+1)^k / 2^a ≤ 2^(k+2) k!.
```
Indeed (a+1)^k ≤ k! binom(a+k,k). Mertens' bound gives
```
    ∑_{p<q} log D_p(k) ≪ 2^k (k log(2k) + log log(3q)).
```
Choose k=floor((1−ε) log log q / log 2) for fixed 0 < ε < 1 and sufficiently large y. The right side is o(log q). The summand in (2) is at most q^{−(1−2ε) log log y / log 2} for sufficiently small ε and large y. Summing even over all integers gives the upper estimate in (1). More generally if m_q ≤ q^{β+o(1)} with 0 ≤ β < 1, the constant in this upper estimate becomes (1−β)/log 2.

## An explicit cover attaining the leading constant

Choose a prime y < q ≤ 2y. Let k = ceil(log q / log 2). Use the first k primes p₁,…,pₖ, including 2, and put B = ∏ p_i. For large y all these primes are at most y. We leave exactly the multiples of B uncovered. Before p_i let b be the product so far. There are 2^(i−1) divisors of b. We need p_i−1 distinct divisors. This works through p₄=7 by inspection. From p₄ ≤ 8, Bertrand’s postulate gives p_i < 2 p_{i−1} ≤ 2^(i−1) for every i ≥ 5.

For each nonzero residue a modulo p_i choose a distinct t dividing b. Take the row zero modulo t and a modulo p_i, of modulus t p_i. On the multiples of b, these rows remove exactly those that fail to be multiples of b p_i. Distinct layers use distinct largest primes. At the final prime q take q different t dividing B and use all residues including zero. Every remaining integer is covered. All q final rows are needed, since each has a private witness among the multiples of B. Discarding redundant earlier rows can only increase the uncovered fraction after removing the q rows.

The divisor count τ(B) = 2^k suffices at the last step. The prime number theorem gives log B ∼ k log k, proving the lower estimate.

For the version allowing up to floor(q^β) copies of each final modulus, take k = ceil(log(q/floor(q^β)) / log 2) and allocate the q phases with that cap. This matches the modified leading constant.

## Scope

There is no assumption that a partial system close to the bound can actually be completed. Distinct shifted primes in Erdős 273 satisfy the upper bound unconditionally if a cover exists. Its matching construction uses unrestricted moduli. Nor do we know that actual periods in Erdős 11 satisfy the multiplicity hypothesis, even for some fixed β < 1. The result for repeated periods is conditional on that hypothesis and applies to recurring covers only.

## Lean boundary and a sharper version of (2)

[SmoothCount](lean/SmoothCount.lean) checks the finite inequality end to end. Its bound takes the count of gaps in a full period H and compares it with H times the sum of fees. The Lean cutoff y includes p **strictly** below y among the smooth primes, so use floor(y)+1 to match the notation above. Take n larger than every modulus and at least this cutoff. The moment products only need depths through n−1. No independent uniformity assumption is needed for the test of the actual full-period gaps. The proof averages all rotations of the starting position against a single initial distribution with the required bounds.

[Allowance](lean/SmoothBill.lean). For each q and cofactor b composed of primes less than q, count the copies M(d) at a modulus d, and form
```
    A_q(b) = ∑_{a≥1} M(b q^a) / q^a.
```
Use **supremum over b**, replacing m_q/(q−1) by sup_b A_q(b). This may be considerably smaller. In the expansion of the moment fix all earlier valuations first, then each of the k slots contributes at most this amount. The Lean proof uses the nested indicator inequality of Dai et al. in place of the expansion. At p, restricting the valuation to be < a gives a group with at most a times the previous budget per profile. [SmoothLayers](lean/SmoothLayers.lean) sums the resulting moment increments, retaining the differences in (2). [SmoothStep](lean/SmoothStep.lean) composes those estimates over the prime coordinates.

The following sections describe the asymptotic and construction checks.

[Clean 41-file replay](SmoothReplay.txt). The upper asymptotic is now checked end to end through [SmoothCopies](lean/SmoothCopies.lean). For every c > 0 with c log 2 + β < 1, for all sufficiently large y, every finite covering with at most q^β copies of each modulus whose largest prime q is at least y satisfies
```
    R(y−1) ≤ exp(−c log y log log y).
```
The eventual cutoff is independent of the system. [SmoothSum](lean/SmoothSum.lean) proves the more flexible hypothesis 2 sup_b A_q(b) ≤ q^(−γ) for any γ > c log 2. The formal proof uses the elementary estimate ∑_{p≤q} 1/p ≤ 4+8 log(2 log q) from the factorial and iteration at the square root of q. For the small prime moment factors it uses the looser log bound 5+4k², sufficient for the same constant.

[Truncating by size](Size.md) gives a version where the early test only uses moduli through a finite size. All later rows are charged together, including arbitrarily high powers of small primes.

## Sharpness checked in Lean

**`Protected.Plant.optimal`** in [SmoothOptimal.lean](lean/SmoothOptimal.lean) proves the limit of −log U(y)/(log log y · log y) is 1/log 2. Here the primes in the early part are strictly below the natural number y, and U takes a supremum just over minimal distinct covers. The upper estimate holds for all covers. The examples themselves are minimal, so the same limit holds for the unrestricted supremum by squeezing. Shifting the cutoff from y to y+1 does not affect the limit.

* [SmoothPlant](lean/SmoothPlant.lean) assigns a different divisor t of the current product B to each desired residue i. The phase at modulus pt can be taken to be Bi. Among integers Bu, it hits exactly the desired u ≡ i modulo p. This version avoids solving any simultaneous equations. It is equivalent to assigning the nonzero residues after multiplying by the unit B modulo p.
* [SmoothExtend](lean/SmoothExtend.lean) doubles the list of usable divisors and proves the complement is precisely the multiples of Bp. [SmoothBuild](lean/SmoothBuild.lean) iterates through any number k of initial primes using Bertrand's postulate and the first four primes. [SmoothFinish](lean/SmoothFinish.lean) completes at q > y and extracts a minimal subcover with at least q gaps per period Bq when q is removed along with all other large prime factors.
* [SmoothPrimeSize](lean/SmoothPrimeSize.lean) uses Chebyshev's elementary lower bound on π(x) in Mathlib. [SmoothChoice](lean/SmoothChoice.lean) takes k=floor(D log y) with D slightly above 1/log 2. The k-th prime is at most (log y)^r for any fixed r>1 and sufficiently large y. Thus log B ≤ Dr log y log log y. This suffices for every constant strictly above 1/log 2. No prime number theorem is needed.

Replay target `SmoothOptimal`. [Axiom report](SmoothOptimal.txt). No new axioms beyond propositional extensionality, choice and quotient soundness. The lower bound for nonzero repetition exponent β is a separate extension.

## The full transition with copies

[SmoothTransition](lean/SmoothTransition.lean) checks the following for **every** fixed 0 ≤ β < 1. Allow at most floor(q^β) copies of each modulus whose largest prime factor is q. Write U_β(y) for the supremal gap left after all rows with prime factors strictly below y, now over all finite covers with these limits. Then
```
    lim −log U_β(y)/(log log y · log y) = (1−β)/log 2.
```
For β ≥ 1, U_β(y) = 1 for every y. For β < 1, the upper estimate is insensitive to the number of copies used in the early part. The matching examples repeat only in the last layer at a prime q > y. [SmoothPack](lean/SmoothPack.lean) checks the copy counts and [SmoothRelease](lean/SmoothRelease.lean) checks coverage and the number of gaps. With m=floor(q^β) use the same divisor for the phases in each group of m consecutive residues, the last group possibly shorter. Distinct divisors are assigned to distinct groups. It suffices that m 2^k ≥ q. [Axiom report](SmoothTransition.txt).

This gives an extremal benchmark for periods as an abstract family. For the prime-square orders in Erdős 11, a bound on available copies does not show they occur at the specific orders used for the lower example.

[Combined replay](Replay.txt) through the sharp limit, repetitions and size cutoff.
