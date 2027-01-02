# Research catalog

[Browse by topic](https://scottleibrand.github.io/squarefree-remainders/) · [Machine-readable results](index.json) · [Proof reuse guide](../REUSE.md) · [Zenodo preprints](zenodo.md) · [Searchable Lean modules](modules/)

Start with the question you are studying. Each entry links to its hypotheses, formal statements or executable checks and related results.

## Squarefree remainders and powers of two

### [OEIS A377587 and Erdős problem 11](../REPRODUCE.md)

a(14) = 218243035014578023 and a(15) = 2196376850869726373. Lean checks the examples. Minimality additionally requires exhaustive C++ search coverage.

[Source](../A15/lean/Minimum15.lean) · [DOI 10.5281/zenodo.25386889](https://doi.org/10.5281/zenodo.25386889) · [PDF](../paper/main.pdf)

### [Smaller upper bounds for OEIS A377587 at 18 and 19](squarefree-windows/README.md)

a(18) ≤ 223017588458225161538135083 and a(19) ≤ 458131698095400953288132771. The first successful exponents for these inputs are 19 and 20. Both bounds improve on the common bound 515708506729544668942859993 in Towell’s evidence for positive exponents. Minimality remains open here.

### [Minimum numbers of distinct prime squares for 60–66 consecutive failures](squarefree-windows/Covers.md)

For lengths 60 through 66 the exact counts are 47, 47, 47, 48, 49, 49 and 50. A 47-prime cover of length 62 requires n ≡ 29 or 202 modulo 225. Choose odd n > 2ᵏ and minimize the number of distinct odd primes whose squares account for every failure at exponents 1 through k.

### [How often does a power of two leave a squarefree remainder?](one-power-law/README.md)

The fraction of positive powers of two leaving a squarefree remainder has a limiting distribution on odd inputs. Its mean is 8/π². A point mass can occur only at zero. Uniform odd inputs and positive exponents. A zero density of failures would still permit individual exceptions.

[Source](one-power-law/lean/AtomRound.lean) · [DOI 10.5281/zenodo.25434083](https://doi.org/10.5281/zenodo.25434083) · [PDF](one-power-law/one-power.pdf) · [Release](https://github.com/scottleibrand/squarefree-remainders/releases/tag/one-power-law-v1.0.0)

### [Squarefree remainders after omitting two powers of two](two-omission/README.md)

The failure proportion converges exactly when no finite covering by odd prime-square order classes exists. Its only possible limit is zero. Positive exponents only. A limiting failure frequency for two omissions must be zero. This leaves isolated exceptions open.

[Source](two-omission/statements/BudgetPeakStatement.lean) · [DOI 10.5281/zenodo.25646559](https://doi.org/10.5281/zenodo.25646559) · [PDF](two-omission/paper.pdf) · [Release](https://github.com/scottleibrand/squarefree-remainders/releases/tag/two-omission-v1.0.0)

### [Squarefree remainders after subtracting one power of two or several](erdos-transfer/README.md)

For each fixed β > 5/8, the original Erdős #11 exception count is O(X^β) exactly when the count of odd inputs failing at any eligible number of distinct positive powers is O(X^β). The original count permits 1. Exact-k sums start at 2 and require 1 ≤ k ≤ H−2. At 5/8 allow positive slack.

[Source](erdos-transfer/statements/PairEndConclusion.lean) · [Zenodo DOI 10.5281/zenodo.25648385](https://doi.org/10.5281/zenodo.25648385) · [Release](https://github.com/scottleibrand/squarefree-remainders/releases/tag/erdos-transfer-v1.0.0)

### [Long runs of nonsquarefree remainders in shorter intervals](run-spacing/README.md)

A bound on the first odd integer for which subtracting each of the first L positive powers of two leaves a nonsquarefree remainder. Lean verifies the finite estimates, including the harmonic averaging step. The asymptotic theorem is proved in the paper. Starts at 2. The finite averaging estimates are formalized and the asymptotic argument is in the paper.

[Source](run-spacing/SpaceAnswer.lean) · [DOI 10.5281/zenodo.25460655](https://doi.org/10.5281/zenodo.25460655) · [PDF](run-spacing/runs.pdf) · [Release](https://github.com/scottleibrand/squarefree-remainders/releases/tag/run-spacing-v1.0.0)

### [Short intervals and periodic coverage by congruence classes](congruence-windows/README.md)

A digit representation transfers Boolean Fourier concentration to congruence classes. A one-sided estimate weakens the reciprocal-tail assumption in Towell’s Theorem 6 to o(1/(log z log log z)). The application to Erdős 11 remains conditional. Lean checks finite identities and inequalities. The Fourier analysis and asymptotic deductions are written proofs.

### [Two bounds for waiting for a squarefree remainder](towell/README.md)

The labelled error exponent improves from 2/3 to 28/43 with arbitrarily small positive slack. The first-occurrence bound improves strictly for positive covering density parameter ρ. For the later 5/8 bound see the separate transfer note. The first occurrence result uses the spacing paper.

[Source](towell/lean/TowellAllConclusion.lean)

### [One squarefree residue class per block suffices](exception-tests/Single-class.md)

Erdős #11 exception bounds transfer from the least populated reduced squarefree class modulo 36 in each dyadic block for every exponent above 28/43. Allows exponent zero. The selected class may change from block to block.

[Source](exception-tests/lean/FibreQuestion.lean)

### [A conditional gap in the number of exceptions to Erdős problem 11](exception-gap/README.md) · [Zenodo DOI 10.5281/zenodo.25675928](https://doi.org/10.5281/zenodo.25675928)

Under either of two hypotheses on base-two Wieferich orders, the exception count has growth exponent at most 5/8 or exactly one. In the second case every interval of length at least X^δ in [0,X] contains at least r^(1−ε) exceptions for length r and all sufficiently large X, for fixed δ > 0 and 0 < ε < 1. Both order conditions remain open. The sparse bound follows from the simultaneous threshold theorem when the periodic residual is positive. Arbitrarily good partial covers give the local lower bound under either test. Neither test decides Erdős problem 11.

### [Waiting probabilities and actual exceptions to Erdős problem 11](waiting-counts/README.md)

An unconditional lower bound in short intervals gives a necessary decay rate for the probability that the first L tries fail. Eventual representation would force decay at least as fast as 2^(−γL) for every fixed γ < 1/2. The reverse implication for counting exponents above 1/2 uses a bound on large square divisors derived from an external sharp higher abc statement. The square-root upper bound also requires positive periodic residual. Neither is used for the necessary condition.

### [Spare powers of two and required prime squares through 257 failures](spare-tries/README.md) · [Interactive graph](https://scottleibrand.github.io/squarefree-remainders/spare-tries/explore.html)

Explore 257 explicit examples for squarefree remainders. Subject to finite screens, a run exhausting every positive power at an odd input above 2^64 needs at least 14 distinct primes above 229 in the first 83 legal tries or fewer. The examples are upper witnesses. The lower bounds use reported search results and separate finite screens. Lean checks the arithmetic implications. Subtraction of 1 is outside this graph.

### [A power saving from the cost of partial prime-square covers](exception-tests/Cover-cost.md)

A power saving in the Erdős one-power problem is equivalent to linear growth of a partial cover cost using small primes and selected base-2 Wieferich primes. Equivalence criterion. A proof of the required cost growth is still needed.

[Source](exception-tests/lean/CoreAnswer.lean)

### [Wieferich orders in finite covers for Erdős problem 11](wieferich-orders/README.md)

A finite cover requires at least 1,601 additional Wieferich primes under Dorais–Klyve or 1,661 under PrimeGrid, using audited factor tables and capacity bounds. At these respective endpoints at least 58 or 93 orders between 1,229 and 10,000 must repeat. For a fixed finite cover of all exponents. Counts exclude 1093 and 3511. A local prime scan alone yields 43 distinct orders. Isolated exceptions remain possible.

## Squarefree patterns and coverings

### [Squarefree binary completions with any fixed positive fraction of free digits](squarefree-digits/README.md) · [Zenodo DOI 10.5281/zenodo.25696011](https://doi.org/10.5281/zenodo.25696011)

The proportion of squarefree completions of an odd binary word tends to 8/π² whenever any fixed positive fraction of bits remains free. The estimate is uniform over all prescribed positions and values. This answers Aleksandr Tuxanidy’s Problem I on prescribing half the digits. The Lean build includes OpenAI’s proof of sharp higher abc. There is no explicit threshold for finite word lengths.

### [Sharp bounds for consecutive integers covered by residue classes with odd or mixed moduli](odd-gaps/README.md) · [Zenodo DOI 10.5281/zenodo.25694057](https://doi.org/10.5281/zenodo.25694057)

Ten residue classes with odd moduli can cover 242 consecutive integers without covering all integers. They cannot cover 243. We give the exact maximum for any number of classes and for individual upper bounds on the powers of two dividing their moduli. Repeated moduli are allowed. At least one integer must be missed. The matching examples optimize over the permitted moduli. For a fixed list of moduli the bound can be strict.

### [How many prime-square hits must a sieve remember?](prime-square-retention/README.md) · [Zenodo DOI 10.5281/zenodo.25665990](https://doi.org/10.5281/zenodo.25665990)

At half-loss tolerance and X = M³, one shift is asymptotically extremal for equal weights on distinct shifts. Arbitrary weights increase the worst exception count by a factor of order log log M. The retained primes have product at most M and may depend on the input. The list is prescribed in advance.

### [Sharp growth of the j-th smallest modulus in a distinct covering system](sharp-coverings/README.md) · [Zenodo DOI 10.5281/zenodo.25673177](https://doi.org/10.5281/zenodo.25673177)

The maximum j-th smallest modulus of a minimal distinct covering system, divided by 2ʲ, converges to a finite positive limit. Shifted primes p−1 satisfy a uniform o(2ʲ) bound.

### [Sharp residual density after removing moduli with large prime factors](large-prime-gaps/README.md)

For distinct covers the sharp leading constant in the decay of the largest uncovered fraction is 1/log 2. Allowing up to q^β copies at largest prime factor q reduces this constant to (1−β)/log 2 for 0 ≤ β < 1. The matching construction uses unrestricted moduli. A separate bound truncates by modulus size. These estimates do not assume a solution to either Erdős problem.

### [Removing the iterated logarithm in Jihui Chen’s Problem 6.3 on covering systems over Dedekind domains](ideal-coverings/README.md) · [Zenodo DOI 10.5281/zenodo.25677558](https://doi.org/10.5281/zenodo.25677558)

A fractional moment removes the iterated logarithm in Jihui Chen’s Problem 6.3. The prime-power weight 1 + (log q)^β/q suffices for β = 3 and even β = 2.99. Assumes finite quotient norms and the stated Mertens upper bound. Multiplicity is bounded per ideal, so different ideals may share a norm.

### [Sharp gap bounds for shifted-prime coverings in Erdős problem 273](erdos-273/README.md)

The 43 admissible divisors of 55,440 leave at least 7,804 gaps. For configuration 427 the optimal tradeoff between total gaps and gaps in the distinguished residue class has slope 9. Exhaustive finite calculations with Lean-checked implications. The stronger 9,429 bound for 371 requires the Pérez–Afwallah estimates. No complete exclusion follows.

### [A uniform 5/8 error exponent for sums and differences of squarefree numbers](uniform-pairs/README.md)

Uniform two-sided error O(X^(5/8+ε)) for ordered squarefree sums and positive differences, including variable cutoffs. Both inputs are bounded by X. Absolute error with arbitrary positive slack, including variable cutoffs.

[Source](uniform-pairs/statements/PairFullCompare.lean) · [DOI 10.5281/zenodo.25646957](https://doi.org/10.5281/zenodo.25646957) · [PDF](uniform-pairs/pairs.pdf) · [Release](https://github.com/scottleibrand/squarefree-remainders/releases/tag/uniform-pairs-v1.0.0)

### [Squarefree pairs in progressions with error exponent 36/65](squarefree-pairs/README.md)

The count of squarefree pairs n and n+h has error O(x^(36/65+ε)) for fixed positive h. The paper also treats arithmetic progressions and families of shifts including powers of two. Keep the shift fixed for the stated 36/65 bound. See the paper for dependence on the progression.

[Source](squarefree-pairs/DegreePairs.lean) · [DOI 10.5281/zenodo.25403888](https://doi.org/10.5281/zenodo.25403888) · [PDF](squarefree-pairs/degree.pdf) · [Release](https://github.com/scottleibrand/squarefree-remainders/releases/tag/degree-pairs-v1.0.0)

### [Squarefree tuples of growing size with error exponent 423/709](squarefree-tuples/README.md)

Uniform error bound for simultaneous squarefree shifts, including squarefree triples and r-tuples. The same bound controls every bounded statistic of the joint prime-square residue record. Includes an independent Lean statement and a self-contained proof. For suitable M and γ > 1 require h^M ≤ X and at most D floor(log₂ X)^γ nonnegative shifts. Error O(X^(423/709+ε)).

[Source](squarefree-tuples/Standalone.lean) · [Zenodo DOI 10.5281/zenodo.25648746](https://doi.org/10.5281/zenodo.25648746)

### [Growth thresholds for power-free translates](power-free-translates/README.md)

For admissible sequences the growth threshold for property Q_k is log a_j of order j^(1/k), up to constants. For squarefree translates this gives √j. Increasing positive integers missing a residue modulo each prime kth power. The threshold is up to constants.

[Source](power-free-translates/PropertyQ.lean) · [DOI 10.5281/zenodo.25403847](https://doi.org/10.5281/zenodo.25403847) · [PDF](power-free-translates/translates.pdf) · [Release](https://github.com/scottleibrand/squarefree-remainders/releases/tag/property-q-v1.0.0)

### [Exact odd-prime residue covering endpoints from 61 to 89](prime-coverings/README.md)

Strict and relaxed residue covering endpoints coincide at each of the seven primes from 61 through 89. At 89 both endpoints are 1373. Finite certificates for the specified seven primes.

[Source](prime-coverings/Bridge.lean) · [DOI 10.5281/zenodo.25434240](https://doi.org/10.5281/zenodo.25434240) · [PDF](prime-coverings/coverings.pdf) · [Release](https://github.com/scottleibrand/squarefree-remainders/releases/tag/prime-coverings-v1.0.0)

## Discrete geometry and applications

### [How much can grocery association rules change with fixed counts?](../applications/groceries/)

Among 9,835 baskets, changing only whole-milk membership can move rule confidence from 50% to 100% in steps of 1/34. Changing 38 baskets flips the 80% decision. Every category total, all 14,196 pair counts and the 4,960 triples among the top 32 categories stay fixed. The alternatives are mathematical examples built from the Groceries dataset.

### [When must the second sender know the first bit?](../applications/feedback/binary/)

One bit per failure guarantees a successful third probe across all 8,589,934,591 tested odd inputs. Exactly ten of 11,025 public phases require the second sender to see the first bit. Each sender knows the phase and its own diagnostic. The first two ranks and the permitted alphabet are fixed. Packed policies and exhaustive computational checks cover odd inputs from 3 through 2³⁴−1.

### [Two bits after a failed squarefree test with 64 available powers](../applications/feedback/menu/)

Four possible replies recover between 98.8911% and 98.8912% of the improvement from full prime information over a fixed pair of probes. Two probes in the independent prime-square model. Lean verifies the finite menu arithmetic. The prime reduction and infinite-product enclosure are separate inputs. The percentage measures recovered benefit, not success probability.

### [Integer bounds on complete outages from partial joint counts](../applications/reliability/)

Two endpoint checks can certify every integer from zero to the smallest reported count. The construction gives explicit binary tables, including when only selected overlapping groups were measured. A sufficient certificate for exact counts on the same population. Failure of the test is inconclusive. It says nothing about future outage rates. Lean checks the abstract construction and exact range. Python checks the numerical examples.

### [Minimum diagnostic alphabets for three squarefree probes](../applications/feedback/)

On all 8,589,934,591 odd inputs from 3 through 2³⁴−1, five symbols per failure suffice with a shared code. A joint encoder needs three symbols total. Both minima have small certificates. Ranks 1 and 2 are fixed after screening multiples of 9, 25 and 49. Only the specified public phase and diagnostic information are available. These bounds are finite computational results.

### [Sparse rulers in integer grids](sparse-rulers/README.md)

Exact minimum product of set sizes for two sets covering all signed differences in a rectangular integer grid. For a single sparse ruler in {0, …, N}ᵈ at fixed N ≥ 1, the d-th root of the minimum mark count tends to √(2N+2). Full signed difference set. The growth limit fixes the side length as dimension increases.

[Source](sparse-rulers/Grid.lean) · [Zenodo DOI 10.5281/zenodo.25648769](https://doi.org/10.5281/zenodo.25648769)

### [ISAC radar codebooks and transmitter selection](../applications/radar/README.md)

Exact maximum with four active transmitters when 3r < M ≤ 4r. With 25 transmitters, 531 receivers and 1594 virtual positions, a gapped layout encodes 15 bits with seven active. Full contiguous sum co-array. Physical spans differ. Three finite checks trust the Lean compiler.

[Source](../applications/radar/Results.lean) · [Zenodo DOI 10.5281/zenodo.25648282](https://doi.org/10.5281/zenodo.25648282)

### [Aachen electric bus scheduling and timetabling](../applications/aachen/README.md)

The five-line instance needs exactly 21 buses with no timetable change. In the 347-trip daytime charging case at seven hours, retiming lowers the minimum from 22 to 21. Separate input variants and Java shift constraints. Uses executable certificates and Java replay.

[Source](../applications/aachen/five.py) · [Zenodo DOI 10.5281/zenodo.25648455](https://doi.org/10.5281/zenodo.25648455)

## Concentration of divisors

### [Integers without three close divisors](three-close-divisors/README.md)

How often can every logarithmic window of a fixed positive width contain at most two divisors? Version 2 bounds the remaining factor in the three-term estimate by explicit powers of log log log x. A positive Airy term separates the leading logarithmic power from the final power of log log x. Lean verifies both directions and the numerical enclosures.

[Paper](three-close-divisors/triples.pdf) · [DOI 10.5281/zenodo.25825726](https://doi.org/10.5281/zenodo.25825726) · [Lean theorem](three-close-divisors/lean/Remainder.lean) · [Source archive](three-close-divisors/triples-sources.zip)

### [Integers without two close divisors](close-divisors/README.md)

How often are consecutive divisors at least a fixed factor apart? Keraitis obtained the logarithmic exponent β. We determine the remaining factor up to constants. The count has order x / ((log x)^β (log log x)^(3/2)), where β = 1 − (1 + log log 3)/log 3.

[Paper](close-divisors/close.pdf) · [Lean theorem](close-divisors/lean/StefComplete.lean) · [Source archive](close-divisors/close-sources.zip)

[The second moment of the Erdős–Hooley Delta-function](hooley/) · [Read online](https://scottleibrand.github.io/squarefree-remainders/hooley/) · [Paper](hooley/paper/hooley.pdf) · [Formal theorem](hooley/lean/Statement.lean) · [Lean replay](hooley/replay.txt) · [Zenodo 1.0.2](https://doi.org/10.5281/zenodo.25891183) · [Hexagon v3](https://hexagonmath.org/2612.11190v3) · Previous editions · [Zenodo 1.0.1](https://doi.org/10.5281/zenodo.25763504) · [First edition](https://doi.org/10.5281/zenodo.25751587) · [Hexagon v2](https://hexagonmath.org/2612.11190v2)

**Attribution correction · 2 January 2027.** Robin Gounder and Samuel Schmidt’s [15 December 2026 preprint](https://github.com/Kohze/erdos-hooley-delta-moments/releases/tag/v1.0.0) also gives the unit-width second moment and the same leading constant (Theorems 1–2). Their results include real moments above one and shrinking windows. We missed this reference in both December editions. Our paper gives an independent Lean proof for every fixed positive width and an explicit lower bound. We claim no priority for the asymptotic.

**Correction · 29 December 2026.** Hoonseok Yoon’s [Paper II, Proposition 4.5(a)](https://hexagonmath.org/pdf/2612.10832v1#page=33) in his [22 December preprint](https://doi.org/10.5281/zenodo.25510714) already gives the unit-width second-moment asymptotic and the same leading constant. We missed this in the first version. The revised edition credits Yoon and gives our independent Lean proof and explicit lower bound on the constant.

For any fixed logarithmic width w > 0, the sum of squared maximum divisor counts through x is asymptotic to c w² x log x, with the same c > 0.37672738274 at every width. The paper identifies c through the maximum of a random subset-sum density.

### Bounds for the leading constant

[A lower bound for the second-moment constant of the Erdős–Hooley Delta-function](hooley-lower/) · [Paper](hooley-lower/peaks.pdf) · [Verification archive](site/conditional-peaks.zip) · [DOI 10.5281/zenodo.25769834](https://doi.org/10.5281/zenodo.25769834)

The leading constant c exceeds 0.425. Comparing the central density with extra peaks from three or four parts improves the previous explicit lower bound of 0.37672738.

[An upper bound for the second-moment constant of the Erdős–Hooley Delta-function](hooley-upper/) · [Paper](hooley-upper/v2/upper.pdf) · [Verification archive](site/fourier-upper.zip) · [Version 1 DOI 10.5281/zenodo.25769832](https://doi.org/10.5281/zenodo.25769832)

The leading constant c is less than 1.133. A degree-14 approximation bounds the two-frequency integral. A second polynomial detects cancellation when one part exceeds half the mass.

Both proofs combine Lean implications with exhaustive external certificate calculations.

## Related project

[Minimum test sets for CLDR plural rules](https://github.com/scottleibrand/cldr-plural-probes) · [DOI 10.5281/zenodo.25434348](https://doi.org/10.5281/zenodo.25434348)
