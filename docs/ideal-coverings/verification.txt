# Removing the iterated logarithm in Jihui Chen’s Problem 6.3 on covering systems over Dedekind domains

[Paper](chen63.pdf) · [Zenodo DOI 10.5281/zenodo.25677558](https://doi.org/10.5281/zenodo.25677558) · [LaTeX](chen63.tex)

Jihui Chen, [*Weighted density bounds for covering systems over Dedekind domains*](https://doi.org/10.48550/arXiv.2610.35139), arXiv:2610.35139v1.

[Chen’s Problem 6.3](https://arxiv.org/pdf/2610.35139v1#page=18) asks whether the extra iterated logarithm can be removed from a density bound for congruence classes over Dedekind domains. A fractional moment gives the requested cubic weight and also works with exponent **2.99**. The proof uses Chen’s upper bound on the sum of reciprocal prime ideal norms.

## Result and prior work

Use the setting of [Jihui Chen, arXiv:2610.35139v1](https://arxiv.org/abs/2610.35139v1), Theorem 1.1 and Problem 6.3. Let D be a Dedekind domain with finite residue norms and
```
    ∑_{N𝔭≤x} 1/N𝔭 ≤ log log x + O_D(1).
```
Fix an integer s≥1. For any 1<k≤3, let β satisfy β(k−1)>2^k−1. Give a prime ideal of norm q the weight 1+(log q)^β/q, the same for its positive powers, and extend multiplicatively to μ. There exists M(D,s,k,β) such that every finite list of classes modulo nonzero ideals I of norm ≥M with at most s occurrences of each ideal has uncovered density at least
```
    (1/2) exp(−4 ∑_I μ(I)/N(I)).                                  (1)
```
The sum counts occurrences. In particular take k=21/10, β=299/100. The needed strict inequality follows from 2^21 · 1000^10 < 4289^10. This goes below 3, so the factor involving log log in Chen's Corollary 1.2 can be omitted. To use β=3 directly there is no need to compare small prime weights.

Chen's Proposition 6.1 about integer moments is correct. The point is to use an increasing convex function of a positive sum instead of expanding the power into a sum over k-tuples. The main comparison is the scalar special case of [Dai, Li, Li and Yi, arXiv:2611.15110, Lemma 3.1](https://arxiv.org/abs/2611.15110) applied on ideal coordinates. See also the original [Balister, Bollobás, Morris, Sahasrabudhe and Tiba method](https://arxiv.org/abs/1811.03547).

## Proof

Order the prime ideals of the common ideal modulus by nondecreasing norm, breaking ties arbitrarily. At step i write q for the norm, α for the fraction of the new coordinate covered by classes whose last prime ideal is i, with earlier coordinates fixed. Conditional on the earlier coordinates, choose the uniform point on the allowed part if α≤θ. Otherwise multiply the uniform density on the allowed part by c=1/(1−θ), allocating the remaining mass uniformly over the forbidden part. This is Chen's (21)–(22). Put θ=0 for q≤Y, and otherwise take c=1+(log q)^β/q. Take Y large enough that c≤2 everywhere. Each step preserves all earlier marginals. A prescribed class at positive depth a of this coordinate has conditional mass at most c/q^a. Distinct prime ideals of the same norm give separate coordinates. These facts only use the Chinese remainder theorem and the sizes of the fibres.

**Fractional moment.** For each previous prime ideal j take independent nonnegative integer T_j with
```
    Pr(T_j≥a) = c_j/q_j^a                       (a≥1).
```
In bounding the expectation of a convex increasing function of a sum of nonnegative multiples of earlier congruence indicators, replace each local test of depth a by [T_j≥a], simultaneously within coordinate j. This can only increase the expectation. Indeed, condition on the preceding coordinates and sweep backwards. Order local tests by increasing depth, with depth zero tests constant. In the telescoping expansion of the convex function, the increment from adding a weight w when a test passes is at most f(B+w)−f(B), with B the sum of the preceding weights. This uses increasing differences. Multiply by the upper probability for that test. The resulting upper bound is attained in the independent model since all the preceding tests pass whenever this one does. Later replaced coordinates are independent, so their values can be held fixed during each step. No independence of the original coordinates was used.

For a row with last depth a, first bound its contribution by q^(−a) times the indicator of its earlier tests. In the comparison model at most s rows have each prescribed valuation vector. Extending the sum to all vectors gives
```
    E α^k ≤ (s/(q−1))^k ∏_{j<i} E (1+T_j)^k.
```
The product is O((log q)^(2^k−1)). Indeed
```
    E (1+T_j)^k = 1 + (2^k−1)c_j/q_j + O_k(1/q_j²).
```
The remainder is uniform for q_j≥2 by comparison with ∑_{a≥2}(a+1)^k 2^(2−a). The sums of 1/q_j² and (c_j−1)/q_j are bounded independently of Y by the Mertens upper bound, using dyadic intervals. Taking logs and using the same upper bound proves the estimate.

**Loss.** At step i the probability of the new forbidden set in the modified law is c E(α−θ)₊. For q>Y it is at most
```
    c θ^(1−k) E α^k  ≪  s^k / (q (log q)^(β(k−1)−(2^k−1))).
```
For every γ>0 the sum of 1/(q (log q)^γ) over prime ideals converges. Group by 2^m≤log q<2^(m+1). The m-th block is O((1+m)2^(−γm)) by the stated Mertens bound. Thus choose Y to make the loss for q>Y at most 1/4. For q≤Y the law is still uniform and the loss is bounded by s times the reciprocal norm sum over ideals supported on these finitely many prime ideals with norm ≥M. This tends to zero by the finite Euler product. Take M to make it at most 1/4.

**Return to uniform density.** The final law P gives the uncovered set R mass m≥1/2. Relative to uniform U, a positive log density increment at step i is bounded by 2α, since the new density factor is at most min(2,1/(1−α)) on the allowed set and at most 1 on the forbidden set. Hence the P-average positive log density is at most twice the sum of Eα, which is at most 2∑ μ(I)/N(I) by conditioning at the prescribed coordinates of each row. Jensen applied on R gives U(R)≥m exp(−2∑ μ(I)/(m N(I))), proving (1).

The argument also applies directly with a common bound on the number of occurrences of an ideal, without a bound on the number of different ideals sharing its norm. No prime counting estimate beyond the Mertens upper bound is needed.

## From coordinates to ideals

[FracResult](statements/FracResult.lean) checks (1) in an abstract finite-coordinate system for 1<k≤3, including both β=2.99 and β=3. The cutoffs depend only on k, β, s and the upper Mertens constant. Only the three standard axioms occur for the stated targets.

The formal proof handles real powers by writing the finite convex increment comparison as a sum by parts, with a clipped transition at each step. It pays at most 1/32 in each of the two loss estimates, which leaves room in the final entropy comparison. To sum the large-coordinate loss with its arbitrarily small power saving γ>0, it telescopes exp(γ(C−S)) at successive partial sums S of 1/q. This only needs the upper Mertens estimate. The formal transition retains only the allowed part of the measure. This is equivalent to marking the discarded paths and carrying only unmarked ones. Its entropy comparison uses the exponential test with parameter 4W+log 2 for the total weighted sum W.

[FracChen](statements/FracChen.lean) checks the actual Dedekind-domain formulation. The targets are `Protected.IdealBound.cube` and `Protected.IdealBound.improved`, both consequences of `Protected.IdealBound.criterion`. The hypotheses are a commutative Dedekind domain with finite quotients by nonzero ideals, and an eventual Mertens upper bound for finite sets of prime ideals. The finite index set is written as a finite subset of the natural numbers, allowing any finite list. The proof handles finite domains too.

* [FracMake](statements/FracMake.lean) sorts the distinct prime ideals by size, forms the depth vectors and proves the support identity. [FracWeight](statements/FracWeight.lean) recovers μ(I)/N(I) exactly, including prime powers.
* [FracModel](statements/FracModel.lean) and [FracTranslation](statements/FracTranslation.lean) give a short way to identify density. Fix any common nonzero ideal J contained in every I. Draw a separate uniform residue modulo J for each prime coordinate. For a fixed vector of draws, the Chinese remainder theorem supplies one element z agreeing with all the draws to the necessary depths. The number of shifts b modulo J for which the vector escapes all translated tests equals the number of escaping residues z+b. Averaging over b recovers the exact count on the common quotient. This holds whatever the distribution of the vector. Uniform draws are needed for the local test probabilities.
* [FracIdeal](statements/FracIdeal.lean) allows every such J. [FracDomain](statements/FracDomain.lean) only asks for the Mertens upper bound eventually. The final theorem uses the intersection of all the moduli as J. The definition of `periodic` is the number of escaping elements in that quotient divided by its cardinality.

## Verification

Run in this directory with Python 3.10+, elan and the pinned Lean and Mathlib 4.35.0 project.

```sh
sha256sum -c SHA256SUMS
lake exe cache get
lake env python3 replay.py
```

[Full local sources](LeanSources.zip) · [Axiom reports](Replay.txt) · [Replay script](replay.py)

The script compiles all 84 project modules in a fresh temporary directory and compares the complete collection of axiom reports. Set LEAN_JOBS=1 for lower memory use. Reading copies under statements match the archive. Extract LeanSources.zip to browse the full dependency tree.

Scott Leibrand. OpenAI Codex generated the mathematical arguments, exposition and proof code. [Apache 2.0](LICENSE).
