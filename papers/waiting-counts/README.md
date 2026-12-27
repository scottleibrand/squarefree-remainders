# When does a waiting probability predict actual exceptions?

The one-sided theorem has no external number-theory hypothesis. The reverse direction assumes the [large-square cap](Pack.md). No assumption on orders of Wieferich primes is needed in either direction.

[Proof of the conditional input from higher abc](Pack.md) · [Short intervals under a positive threshold](Intervals.md) · [Alternative geometric argument](Grid.md)

## The question

Subtract the positive powers 2, 4, …, 2ᴸ from odd n. Let D(L) be the limiting fraction of odd inputs on which all L tries fail. For the original problem we can also subtract 1, and we must stop when the next power is too large.

Take an interval (n,n+N] in one binary band (2ᴸ,2ᴸ⁺¹]. Let E count the odd inputs there on which **all** legal tries fail, including exponent zero. Count interval length using all integers. Put

    m(L) = (D(L)+D(L+1))/4,                  P = N m(L).

For residue 1 mod 4, subtracting 1 already fails. For residue 3 mod 4, failure there requires an odd prime square. The second experiment uses the exponents 0 through L. Multiplication by 2 is a permutation modulo each odd prime square, so those exponents in the model have the same joint law as 1 through L+1. Each residue contributes one fourth of all inputs. In the formal statements α(L)=D(L)/2.

It is possible for P to be far below 1. We seek a comparison that retains its meaning for rare events. The previous uniform absolute error of order X^(5/8+ε) alone ceases to give relative accuracy below that scale.

## Results

**1. Unconditional lower estimate in short intervals.** Fix B>0 and 0<η≤1/2. Uniformly for sufficiently large N with 2ᴸ≤Nᴮ,

    E ≥ (1−N^(−η/2)) P − 6 √N N^(3η).                                    (1)

In particular if P≥N^(1/2+δ) for fixed δ>0 then E≥(1−o(1))P. The constants and threshold may depend on B and δ. This applies to each interval separately. Choose η<δ/3. It also applies when the starting point is much larger than the interval. The one-sided nature matters. Large prime squares omitted by the cutoff can only add failures.

**2. Both directions with the external height inequality.** If n+N≤X and 0<η≤1/2, then uniformly for sufficiently large X,

    |E−P| ≤ X^(−η/2) P + 2 X^(1/2+4η).                                     (2)

For 0<δ≤1/2 and P≥X^(1/2+δ), take η=2δ/9. Then

    |E/P−1| ≤ 3 X^(−δ/9).

Here the absolute error uses the endpoint scale. The lower estimate (1) only uses the length scale.

**3. Counting exponents.** Let E(X) count all exceptions up to X. For every fixed β>1/2,

    E(X) ≪ X^β       implies       D(L) ≪ 2^(−(1−β)L).                     (3)

This direction is unconditional. With the height input the converse also holds. In particular, if all sufficiently large odd integers have representations, then D(L)≪_γ 2^(−γL) for **every γ<1/2**, unconditionally. This does not assume there is a finite cover whenever exceptional inputs occur infinitely often.

For the proof take N=2ᴸ in (1), with 1/2+3η≤β. The main coefficient is eventually at least 1/2 and m(L)≥D(L)/4. Conversely use (2) with X=2ᴸ⁺¹ and 1/2+4η≤β. Use m(L)≤D(L)/2 and sum the geometric series. The cutoff β=1/2 itself is excluded.

**What could this settle?** A counterexample to the necessary decay in (3), along any infinite sequence of L, would disprove eventual representation. If the periodic residual ρ is positive then an [earlier theorem](https://scottleibrand.github.io/squarefree-remainders/one-power-law/) gives −log D(L)∼ρ L log L, much faster than required here. In that case the remaining issue is unusually early individual exceptions. Neither estimate excludes them.

## Why an error relative to P is possible

The model gives each prime p an independent uniform digit modulo p². A digit matching 2ᵉ spoils try e. Work with one fixed residue j∈{1,3} mod 4 and the corresponding set U of exponents. In what follows j is held fixed when altering odd prime digits. Include its probability 1/4 in all model masses.

### A. Repair one surviving try

Choose a bank of more than |U| odd primes ≤Y, with Y≥2. Fix a configuration leaving at most k+1 tries uncovered. If it needs one more hit, protect one existing witness per covered try. Some prime in the bank remains free. Change its digit to hit one of the holes. The new state leaves at most k holes.

For any prescribed new digit at p, at most p² original states have a given image. The choice of prime has at most Y possibilities and the choice of exponent at most Y. Writing Qₖ for the mass with at most k holes gives

    Qₖ₊₁ ≤ (1+Y⁴) Qₖ,             Qₖ ≤ (1+Y⁴)ᵏ Q₀.                          (4)

All other digits and the modulo-four test are preserved. It is harmless if the prime being changed originally matched several positions. We preserved a witness for each of them.

### B. Truncate in the model

Fix a maximum shift Z>1. A prime p>Z^ξ hits at most K=⌈1/ξ⌉ of the positions. Indeed its period d has p<2ᵈ. All possible matches have the same residue mod d, and every exponent is <Kd.

Start with the primes ≤T, where T≥floor(Z^ξ) and the bank is included. Add further primes one at a time. A newly complete configuration must use one of the new prime's at most W active digits, where W bounds the number of shifts being tracked. Before that draw it had at most K holes. Equation (4) bounds the increase at p by W(1+Y⁴)ᴷ/p² times the final mass Q. Thus

    0 ≤ Q−Q₀(T) ≤ [W(1+Y⁴)ᴷ/T] Q.                                          (5)

The same inequality holds at the limit of all primes. No upper bound on Q was needed. The cost is measured against Q itself.

### C. Count actual small-prime records

Take a scale R≥N and T=floor(R^η). Keep at most C log R distinguished digits at each p≤T. The others look identical. For any function F of this record with |F|≤1, any fixed residue mod d², d≤√R coprime to the recorded primes, the difference between its sum over the progression inside the interval and (N/d²) times its independent mean is at most

    3 √R R^(3η) / d^(1+η).                                                   (6)

This estimate is independent of the starting point. The 1+η power of d makes the errors summable over prescribed extra primes.

Here is the accounting. Process the primes in descending order. At each prime write F as its value with the prime omitted plus one difference for each distinguished digit. The difference doubles the bound for F. Restrict to the corresponding progression by CRT. Its new square root modulus is multiplied by p. Stop once the running square root modulus a exceeds √R. It never exceeds √R R^η. At an ordinary leaf rounding costs at most 1 per unit bound. At a stopped leaf the absolute value and the mean together cost at most 1+2N/a²≤3. Both charges are bounded by 3(√R R^η)^(1+η)/a^(1+η).

After summing the branches this initial charge is multiplied by at most

    ∏_{p≤T} (1+2C log R / p^(1+η)) ≤ R^η

for sufficiently large R. For example use log(1+u)≤2u^s with s=1−η/2 so s(1+η)>1. The logarithm of the product is O((log R)^s). This proves (6).

### D. Put the costs together

For the lower bound use R=N and Z=Rᴮ. In (5) use ξ=η/B, so Z^ξ=R^η. The logarithmic bound on the number of shifts holds with a constant depending on B. Use (6) with d=1 on the event that all tries have small witnesses. Every input counted that way is a true failure. Use (5) for the lost model mass.

For the upper bound use R=Z=X and ξ=η. By the [one-input proposition](Grid.md), at most D(η) positions of an odd input can have square witnesses above the cutoff. Thus a lost actual input has at most D(η) holes in its small-prime record, and it lies in one of

    n′ ≡ 2ᵉ mod p²,                 T<p≤√X, e∈U.

Apply (6) on each such progression with d=p, F the indicator of at most D(η) holes in the correct phase. The expected terms cost at most W(1+Y⁴)^D(η)/T times the predicted count by (4). The summed errors cost at most 3 √X X^(3η) W ∑_{p>T}p^(−1−η). We may count inputs more than once for this upper bound. The small-prime mean for complete failure is at most the full one.

In either direction take K at least the applicable constants and Y=R^γ with γ=η/(2(1+5K)). There are more than enough bank primes by the elementary prime-count lower bound. For large R, 2W≤Y, 1+Y⁴≤Y⁵, T≥R^η/2, so W(1+Y⁴)ᴷ/T≤R^(−η/2). The absolute cost in (2) absorbs the remaining logarithm and constants into R^η. Add the two phases to obtain (1) and (2).

## Proof guide and prior work

**External input.** The Lean deduction in [PackAnswers](statements/PackAnswers.lean) uses the statement of sharp higher abc as an explicit premise. Its proposition and seven definitions were compared with the pinned upstream source. The upstream proof was not compiled in this replay. For the unconditional results start with `Repair.short`, `Repair.necessary` and `Repair.last`.

* [RepairRatio](statements/RepairRatio.lean), [RepairTruncate](statements/RepairTruncate.lean) and [RepairAP](statements/RepairAP.lean) give (4), (5) and (6). The finite statement of (6) is `Repair.Uniform`. [RepairCompare](statements/RepairCompare.lean) combines them at finite cutoffs.
* [RepairLengths](statements/RepairLengths.lean), `Repair.short`, is (1). [RepairBand](statements/RepairBand.lean), `Repair.bands` and `Repair.crossing`, gives (2) and its relative consequence under `Defect.SquareCap`, now also deduced from [sharp higher abc](Pack.md). The [exact conversion](statements/RepairExact.lean) includes the zeroth power. [RepairCriterion](statements/RepairCriterion.lean) separates `necessary`, `criterion` and `last` in (3). The one-sided proofs import files defining the stronger result but never invoke the height assumption.
* The model, the labelled inclusion-exclusion tree and the identity for the two phases build on the project's [earlier counting work](https://scottleibrand.github.io/squarefree-remainders/erdos-transfer/) and [price criterion](https://scottleibrand.github.io/squarefree-remainders/cover-cost/). See [Towell](https://doi.org/10.5281/zenodo.25440461) for the related waiting-time law and comparison with the work of others. [Harman and Paquin](https://arxiv.org/abs/2610.07214) consider fixed small windows for primes in one residue class. [Tolev](https://doi.org/10.1142/S179304210600053X) studies simultaneous squarefree tuples in short intervals. Additional attribution for the external height step is in the [grid note](Grid.md). These checks are not an exhaustive priority search.

## Verification

Run in this directory with Python 3.10+, elan and the pinned Lean and Mathlib 4.35.0 project.

```sh
sha256sum -c SHA256SUMS
lake exe cache get
lake env python3 replay.py
```

[Full local sources](LeanSources.zip) · [Axiom reports](Replay.txt) · [Replay script](replay.py)

The script compiles all 326 project modules in a fresh temporary directory and compares the complete collection of axiom reports. Set LEAN_JOBS=1 for lower memory use. Reading copies under statements match the archive. Extract LeanSources.zip to browse the full dependency tree.

Scott Leibrand. OpenAI Codex generated the mathematical arguments, exposition and proof code. [Apache 2.0](LICENSE).
