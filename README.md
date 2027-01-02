# Squarefree remainders and related research

[Browse all results](https://scottleibrand.github.io/squarefree-remainders/) · [Research catalog](papers/) · [Machine-readable index](papers/index.json) · [Proof reuse guide](REUSE.md)

## Erdős problem 11

Can every odd integer greater than one be written as a positive squarefree integer plus a positive power of two? The question remains open.

- **How long can the first attempts fail?** We computed [a(14) and a(15) of OEIS A377587](A377587.md). Lean checks the examples. Minimality also relies on the [exhaustive search](REPRODUCE.md).
- **Longer failure runs.** See the [upper bounds for a(18) and a(19)](papers/squarefree-windows/) and [exact prime counts for 60–66 failures](papers/squarefree-windows/Covers.md).
- **How frequently do attempts succeed?** See the [limiting distribution](papers/one-power-law/), [long runs](papers/run-spacing/) and [comparison with Towell](papers/towell/).
- **What changes when we subtract several powers?** See the [exception-count equivalence](papers/erdos-transfer/) · [DOI](https://doi.org/10.5281/zenodo.25648385), [two omissions](papers/two-omission/) and two criteria using [one residue class](papers/exception-tests/Single-class.md) or [partial coverings](papers/exception-tests/Cover-cost.md).

- **How many exceptions could there be?** [A conditional gap in the exceptional count](papers/exception-gap/) · [PDF](papers/exception-gap/gap.pdf) · [Zenodo DOI 10.5281/zenodo.25675928](https://doi.org/10.5281/zenodo.25675928)

- [Waiting probabilities and actual exceptions to Erdős problem 11](papers/waiting-counts/)

- [Spare powers of two and required prime squares through 257 failures](papers/spare-tries/) · [Interactive graph](https://scottleibrand.github.io/squarefree-remainders/spare-tries/explore.html)

- **Could finitely many prime squares block every exponent?** See the [necessary Wieferich orders and repetitions](papers/wieferich-orders/).

## Concentration of divisors

[The second moment of the Erdős–Hooley Delta-function](papers/hooley/) · [Read online](https://scottleibrand.github.io/squarefree-remainders/hooley/) · [Paper](papers/hooley/paper/hooley.pdf) · [Formal theorem](papers/hooley/lean/Statement.lean) · [Lean replay](papers/hooley/replay.txt) · [Zenodo 1.0.2](https://doi.org/10.5281/zenodo.25891183) · [Hexagon v3](https://hexagonmath.org/2612.11190v3) · Previous editions · [Zenodo 1.0.1](https://doi.org/10.5281/zenodo.25763504) · [First edition](https://doi.org/10.5281/zenodo.25751587) · [Hexagon v2](https://hexagonmath.org/2612.11190v2)

**Attribution correction · 2 January 2027.** Robin Gounder and Samuel Schmidt’s [15 December 2026 preprint](https://github.com/Kohze/erdos-hooley-delta-moments/releases/tag/v1.0.0) also gives the unit-width second moment and the same leading constant (Theorems 1–2). Their results include real moments above one and shrinking windows. We missed this reference in both December editions. Our paper gives an independent Lean proof for every fixed positive width and an explicit lower bound. We claim no priority for the asymptotic.

**Correction · 29 December 2026.** Hoonseok Yoon’s [Paper II, Proposition 4.5(a)](https://hexagonmath.org/pdf/2612.10832v1#page=33) in his [22 December preprint](https://doi.org/10.5281/zenodo.25510714) already gives the unit-width second-moment asymptotic and the same leading constant. We missed this in the first version. The revised edition credits Yoon and gives our independent Lean proof and explicit lower bound on the constant.

For any fixed logarithmic width w > 0, the sum of squared maximum divisor counts through x is asymptotic to c w² x log x, with the same c > 0.37672738274 at every width. The paper identifies c through the maximum of a random subset-sum density.

## Squarefree correlations and sieve methods

[Squarefree binary completions with any fixed positive fraction of free digits](papers/squarefree-digits/) · [PDF](papers/squarefree-digits/digits.pdf) · [Zenodo DOI 10.5281/zenodo.25696011](https://doi.org/10.5281/zenodo.25696011)

- [Pairs in progressions](papers/squarefree-pairs/) · [Uniform estimates for sums and differences](papers/uniform-pairs/) · [Tuples of growing size](papers/squarefree-tuples/) · [DOI](https://doi.org/10.5281/zenodo.25648746)
- [Power-free translates and Property Q](papers/power-free-translates/) · [Exact prime covering endpoints](papers/prime-coverings/)

- [How many prime-square hits must a sieve remember?](papers/prime-square-retention/) · [PDF](papers/prime-square-retention/retention.pdf) · [Zenodo DOI 10.5281/zenodo.25665990](https://doi.org/10.5281/zenodo.25665990)

- [Short intervals and the tail condition in Towell’s Theorem 6](papers/congruence-windows/)

## Covering systems

[Sharp bounds for consecutive integers covered by residue classes with odd or mixed moduli](papers/odd-gaps/) · [PDF](papers/odd-gaps/odd.pdf) · [Zenodo DOI 10.5281/zenodo.25694057](https://doi.org/10.5281/zenodo.25694057)

[Sharp growth of the j-th smallest modulus in a distinct covering system](papers/sharp-coverings/) · [PDF](papers/sharp-coverings/coverings.pdf) · [Zenodo DOI 10.5281/zenodo.25673177](https://doi.org/10.5281/zenodo.25673177)

[Sharp residual density for covers with large prime factors](papers/large-prime-gaps/)

- [Removing the iterated logarithm in Jihui Chen’s Problem 6.3 on covering systems over Dedekind domains](papers/ideal-coverings/) · [Zenodo DOI 10.5281/zenodo.25677558](https://doi.org/10.5281/zenodo.25677558)

## Erdős problem 273

[Sharp bounds for shifted-prime coverings](papers/erdos-273/) · [Configuration 427 and residual densities](papers/erdos-273/frontier/Frontier.md)

## Applications

| Question | Evidence |
| --- | --- |
| [Two bits after a failed squarefree test with 64 available powers](applications/feedback/menu/) | Finite Lean checks and probability calculation |
| [When must the second sender know the first bit?](applications/feedback/binary/) | Two packed policies and exhaustive checks |
| [How much can grocery association rules change with fixed counts?](applications/groceries/) | 18 witnesses and a full recount |
| [Minimum diagnostic alphabets for three squarefree probes](applications/feedback/) | 350 lower-bound witnesses and an exhaustive forward scan |
| [Integer bounds on complete outages from partial joint counts](applications/reliability/) | Lean proof and integer witness generator |
| [How many active transmitters preserve a contiguous radar sum co-array?](applications/radar/) · [DOI](https://doi.org/10.5281/zenodo.25648282) | Lean proofs and finite checks for ISAC codebooks |
| [When does a timetable change save a bus in Aachen?](applications/aachen/) · [DOI](https://doi.org/10.5281/zenodo.25648455) | Schedules, lower bounds and Java replay |
| [How many marks does a sparse ruler need in high dimensions?](papers/sparse-rulers/) · [DOI](https://doi.org/10.5281/zenodo.25648769) | Lean proofs of the finite bounds and limiting growth rate |

## Further reading

[The Republic of Factors](blog/republic-of-factors/) · [How the sieve works](METHODS.md) · [Software regression examples](applications/regression-checks/) · [Searchable Lean modules](papers/modules/)

OpenAI Codex generated the research software and proofs. Each result documents its assumptions and verification procedure.

## License

The code, proofs, documentation, evidence and paper in this repository are available under the [Apache License 2.0](LICENSE). James Campbell Ross Stuart Kerr’s [comparison program](search/bench/kerr.cpp) retains its [original license](search/bench/Kerr-LICENSE.txt).
