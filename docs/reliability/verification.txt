# How many complete outages can identical joint counts hide?

[The grocery experiment](../groceries/) shows how a specific association rule can cross an 80% threshold even when all non-milk purchases and thousands of joint counts stay fixed.

Suppose an archive contains a million observation rows for 32 components. Each component failed 10,000 times. Each pair failed together exactly 100 times, precisely what pairwise independence predicts. How often did **all 32** fail together?

**Every integer from 0 through 100 is possible.** Here are the two extremes. A pair-only row has precisely two failures.

| Exact failure pattern | Zero outages | 100 outages |
|---|---:|---:|
| All components | 0 | 100 |
| Each of the 496 pairs alone | 100 | 0 |
| Each of the 32 singletons alone | 6,900 | 9,900 |
| None | 729,600 | 683,100 |

If a particular triple failed together exactly once, the sharp range becomes 0 through 1. The value of the additional measurement matters. Knowing that someone recorded a triple gives no such guarantee by itself.

These are synthetic counts from one population. They describe what the summaries can hide in that archive. They give no forecast of future outages. If the raw observations are available, count the event directly.

## A two-endpoint certificate

Let F be **any** family of proper subsets of the components that includes the empty set. For each S in F, let c(S) count rows where at least all components of S failed. Thus c(∅) counts all rows. Assume nonnegative integer counts and put m = min c(S). Every complete outage contributes to every count, so its multiplicity q lies between 0 and m.

Assign q rows to the full failure set. Use only patterns in F for the remaining rows. Visit the sets in decreasing order of size, assigning the following multiplicity to rows with exactly S failing.

    a_S(q) = c(S) − q − Σ a_T(q)     over T in F strictly containing S

**Test each multiplicity at q = 0 and q = m.** If all are nonnegative at both ends, every integer q between them is feasible, even allowing other patterns in competing explanations.

Each multiplicity is affine in q with integer coefficients by descending induction. Its minimum on an interval occurs at an endpoint. For integer q the multiplicities are therefore nonnegative integers. The recursion matches each count, including the total population, and later assignments cannot disturb earlier counts. At most |F|+1 distinct patterns suffice. This works even for m = 0. Computing the coefficients takes O(|F|²) subset tests and integer arithmetic operations.

### Two reasons the test is useful

* **Missing lower-order measurements.** With 20 rows and just two overlapping pair counts c(AB)=7 and c(BC)=4, use q copies of ABC, 7−q of AB, 4−q of BC and 9+q clean rows. No singleton counts are needed.
* **Overlapping events.** With one million rows, 32,000 failures per component and 1,024 per pair, the singleton counts sum to more than the population. Even so, for every q from 0 through 1,024, use 1,024−q copies of each pair alone, 256+30q of each singleton alone and 483,904−465q clean rows alongside the q complete outages.

A failed test is inconclusive. For three components with five failures each over ten rows and only singleton counts, at q=0 the recursion assigns 15 singleton rows. Yet q copies each of ABC and the empty pattern and 5−q copies each of AB and C work for every q from 0 through 5. The unreported AB pattern makes the difference.

## Verification and scope

[Endpoint.lean](Endpoint.lean) uses Lean 4.35.0 and its standard library. In the general theorem each pattern contributes to a Boolean list of observations. The incidence matrix on the selected patterns has diagonal ones and zeros below the diagonal. For this application take the pattern type to be proper subsets, use inclusion for `hits`, and list the distinct measured subsets in increasing size. The all-failure count is the separate q. Constant affine weights allow arbitrary competing integer tables.

* `Endpoint.support` verifies the pattern list in the constructed table.
* `Endpoint.endpoints` verifies the construction for every intermediate integer.
* `Endpoint.exact_range` proves both directions using any measured count whose endpoint passes. The upper bound holds for all competing tables, including those with unreported patterns.

Run in this directory with Lean and Python 3.10+.

~~~sh
lean Endpoint.lean > actual.txt && diff -u Axioms.txt actual.txt
python3 -B endpoints.py
~~~

[The axiom report](Axioms.txt) uses only propositional extensionality and quotient soundness. The [Python implementation](endpoints.py) separately checks the [examples](examples.txt), using bit masks and returning a witness constructor or None. The formal proof covers the abstract certificate. The Python implementation and numerical examples are executable checks.

## Related work

[Berend, Ernst, Kontorovich and Kumar, Theorem 2.2](https://arxiv.org/pdf/2407.18688#page=6) gives the small-probability maximum for equal k-wise independent bits. This covers the pairwise upper endpoints here. [Calders and Goethals](https://adrem.uantwerpen.be/bibrem/pubs/CALDERSPKDD02.pdf#page=3) use inclusion-exclusion to obtain tight itemset bounds when all strict subset counts are supplied. [Drton and Richardson](https://arxiv.org/abs/0707.3794) discuss Möbius inversion for binary data. The certificate above uses a triangular part of the incidence matrix to construct integer witnesses from incomplete observations. General marginal constraints can exhibit large differences between real and integer bounds, as [Sullivant](https://arxiv.org/abs/math/0405038) shows.

Scott Leibrand · OpenAI Codex generated the arguments, exposition, implementation and Lean proof. [Apache 2.0](../../LICENSE).
