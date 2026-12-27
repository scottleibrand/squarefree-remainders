# Large square divisors in one row of powers of two



A separate result for Erdős 11 is the [square-root estimate](Intervals.md) for low success counts on every long prefix, in arbitrary intervals. Its new input is the constant bound below for a single integer. Neither argument assumes (H), (L), (S), an empirical prime search or a bound on the number of Wieferich primes.

The original geometric deductions below are Lean-checked **from an explicit hypothesis**. The mathematical source of the hypothesis is OpenAI's recent [effective truncated Vojta inequality, Theorem A, pp. 2–3](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf). This note treats that input as external throughout. See also the [upstream formalization scope](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/docs/383.md). There is no claim of priority or a proof of Erdős 11 here.

## One integer at a time

For a positive integer m let rad(m) be the product of its distinct prime divisors, with rad(1)=1.

**Proposition.** Accept the product-of-lines input below. Fix any δ>0. For every odd n>1, at most D(δ) of the exponents e≥0 with 2^e<n can satisfy

    rad(n − 2^e) ≤ n^(1−δ).                                                (1)

In particular at most that many can have u² dividing n−2^e with u≥n^δ. The root u need not be prime or squarefree. The constant is independent of n, the length of the run, the size of the available primes and the distances between the exponents.

For the implication, write m=n−2^e=u²v. Then rad(m)=rad(uv)≤uv=m/u. This uses the square divisors together. It applies even when no single prime reaches the threshold.



## External input and its specialization

Write x=a/(a+b) for coprime positive integers a,b. Put h(x)=log(a+b), and T(x) equal to the primes dividing ab(a+b). For any set S of primes put w(S)=∑_{p∈S} log p. Natural logarithms are used throughout.

For every integer k≥1 and every ε>0 suppose there is a nonzero polynomial P over the rationals in k variables such that

    (1−ε) ∑ h(x_i) ≤ w(⋃ T(x_i))                                           (2)

whenever x_i are such fractions and P(x_1,…,x_k)≠0. Indices run from 1 through k. The right hand side counts a prime once even at an intersection. No additive constant is needed. This is precisely [Defect.HeightInput](statements/DefectContact.lean).

To get (2) from Theorem A, use X=(P¹)^k over the rationals with the product integral model and the reduced boundary given by 0,1,∞ in each coordinate. The divisor has simple normal crossings. The log canonical bundle is O(1,…,1). Take the same bundle for A. With the Segre presentation both heights equal the sum of the factor heights, since the maximum coordinate norm of a pure tensor is the product of the maxima at each place. For x_i as above the factor height is log(a_i+b_i). The point field is the rationals, so the discriminant term vanishes. Off the archimedean place the boundary has contact at exactly the union in (2), using primitive coordinates [a_i : a_i+b_i]. Omitting any further finite places can only reduce that count.

Use the positive-dimensional clause of Theorem A prescribing additive constant zero. The exceptional closed set is proper. On the standard dense affine chart a nonzero rational polynomial vanishes on it. The reported procedure computes equations for it. Choose one with nonzero restriction. For a real ε>0 use a smaller positive rational parameter and weaken the result using h≥0. For rational parameters this gives a computable degree bound. We have not executed that procedure.

## A common set of primes plus a separate allowance for each fraction

Fix δ>0, B>0. Let F be any finite set of distinct fractions of this form. Suppose h(x)≥H>0 for x∈F. Suppose a single set S of primes satisfies

    w(S) ≤ B H,           w(T(x) ∖ S) ≤ (1−δ) h(x)    for every x∈F.       (3)

Then |F|≤D(B,δ) independently of S and H.

Choose k>2B/δ, ε=δ/2 and take P from (2). If |F| exceeds the total degree of P, there is some tuple in F^k with P≠0 by polynomial interpolation (or Schwartz–Zippel). For that tuple the union in (2) costs at most BH+(1−δ)∑h(x_i). This forces δkH/2≤BH, a contradiction. Repeated coordinates pose no difficulty. One may use the maximum individual degree in the interpolation step. The formal proof uses the total degree.

Taking F to be the fractions 2^e/n in (1) and S the primes dividing 2n proves the proposition with B=2, H=log n. Indeed these fractions are distinct and reduced, and the only primes outside S that they need divide their individual remainders.

Two further consequences are useful for comparison.

* For any n>1 the **number of coprime splits** n=a+b with rad(a)rad(b)≤n^(1−δ) is O_δ(1). Take S to be the prime factors of n.
* One may replace the powers of two by any set of distinct positive shifts t<n coprime to n whose combined prime support has weight ≤B log n. Only O_{δ,B}(1) can give rad(n−t)≤n^(1−δ). The primes of n add at most log n to the common allowance.

The proof is short because each new coordinate can add nearly its whole height in fresh primes. Only the fixed shortfall δ must eventually overwhelm the common allowance.

## Attribution and verification

* [Dave Goel, §6, especially Lemma 6.2](https://doi.org/10.5281/zenodo.25148806) already uses a Cartesian grid in the same product of marked lines, computes the heights and uses the same union of contacts. His unit equation application first compresses the union of all contacts. We use the grid with (3), allowing a private contribution as large as (1−δ)h(x) at every point. [Xihe Qiu, Proposition 5.2](https://doi.org/10.5281/zenodo.25202121) gives a common support theorem in higher dimensions. These are substantial precedents.
* [Jingzhi Chen](https://doi.org/10.5281/zenodo.25421396) uses truncated heights for large square divisors of fixed polynomial values in boxes. The measurement here is over the powers subtracted from one fixed n. OpenAI's [moving binary forms, Theorem B](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/The-abc-conjecture-December-11-2026/paper.pdf) on Y∏_{i=0}^{k−1}(X−2^iY) at [n : 2^e] would control the total defect in a fixed consecutive block. Selecting arbitrary positions from a grid gives the constant bound for the entire row.
* [DefectGrid](statements/DefectGrid.lean) proves the escape step. [DefectBudget](statements/DefectBudget.lean) proves (3), including a version in which the common cost is compared to the exact allowance at each point. [DefectRadical](statements/DefectRadical.lean), [DefectSplit](statements/DefectSplit.lean) and [DefectPowers](statements/DefectPowers.lean) give the integer results.

* The proof from the product-of-lines inequality treats that inequality as external. For the direct arithmetic route see [the higher abc argument](Pack.md).
