# How much can different prime coordinates share?

[Erdős problem 11](README.md) · [Earlier bounds](Supply73.md)

A finite cover uses one class of exponents per odd prime p, with period d the order of 2 modulo p². Its classes must together cover every positive exponent. A cover would give arbitrarily large exceptions by CRT. Periodicity includes exponent zero. A succession of exceptions with different causes need not give any such cover.

## Results and assumptions

| Minimum additional base-2 Wieferich primes in a finite cover | Previous GitHub version | Now |
|---|---:|---:|
| A, Dorais–Klyve through 6.7 × 10^15 | 1525 | **1601** |
| B, PrimeGrid reported through 2^64 | 1606 | **1661** |

These alternatives count distinct primes beyond 1093 and 3511. The cutoffs refer to prime values. Neither external search was rerun. Both results also use the [Cunningham audit and extension](Supply73.md) and [Eliott Cassidy project's order capacities and credits](Verification.md). The numerical results use external computations. Lean checks mathematical steps specified below.

At the respective lower bounds a hypothetical minimal cover has further restrictions.

| Necessary condition at exactly the indicated budget | A, 1601 | B, 1661 |
|---|---:|---:|
| Possible largest prime factor of any period | 83, 89, 97, 101, 103, 107, 109, 113, 127 | 89, 101, 103, 107, 109, 113 |
| Required additional primes with periods 1229 to 10000 | ≥603 | ≥840 |
| Distinct periods in that range used at least twice | ≥58 | ≥93 |
| Distinct periods in that range used at least ten times | ≥28 | ≥23 |

For the last line we take the better of two valid checks below. No construction is asserted. Under B **every prime from 17 through 79 must occur as a factor of some period**. At least 20 additional primes must come from periods 1387, 1533, 1679, 1825, 1971, 2117, 2920, 3066 or 3504, each with largest prime factor 73. At least three of these nine periods repeat. The analogous group at 79 needs at least 25 primes and three repeated periods. The [complete trace](hall_partial.txt) gives its eight options. A repeated period d needs different prime squares in the same primitive part Φ_d(2). This is a testable arithmetic target.

## 1. Price the positions throughout the computation

Use the [earlier layer recurrence](Verification.md) and [partner test](Partners.md). A layer r contains periods whose largest prime factor is r. Translate the phase of period six to zero, filling in missing wheel rows if necessary. There are four profiles, named by their survivor counts 310,317,320,326 in 420 positions. The [witness reader](wheel_prices.py) checks all 420 pairs of phases for periods 20 and 21 by explicit affine permutations. The permutations preserve classes modulo each divisor of 420. Only the wheel prices need transporting.

Give each surviving position a nonnegative weight ≤1 and the rest zero. A row of period d can remove at most

    w(d) = max over j of sum of weights at i ≡ j mod gcd(420,d), divided by lcm(420,d).

This follows by CRT and charges the row only for compatible positions. [GapPrices](statements/GapPrices.lean) checks the single-row bound and the sum over all rows. The initial weighted fraction is the sum of weights divided by 420. For r>7, the earlier gaps with their weights recur equally on each r-residue. Thus for a lower bound g on that weighted fraction, subtract at most min(w(d),g/r) for each new row and truncate at zero. This is safe since the truncated residual is nondecreasing in g. Where the untruncated value is positive, fewer than r terms can be clipped at g/r. Process all splits of the budget, granting unused slots, and round credits up and gaps down at scale 10^12. Unlisted orders receive 1/10001 even if incompatible. The highest factor of a minimal cover is at most the budget plus three by [multiplicity](statements/CoverLayers.lean).

At each possible last layer with h paid rows, require at least r rows including free ones. The existing singleton test uses the ordinary gap density, which is at least the weighted bound. At r>13 removing the ordinary row leaves at least r−1 residues requiring paid coverage. The [joint partner pass](Partners.md) still applies to weighted hits. For a row rt with t coprime to r, the chosen class modulo t contains weighted earlier gaps of mass x. This row hits x/r. Each partner ru can help on that class by at most the lesser of its own weighted hit mass and 1/(r lcm(t,u)), since weights are at most one. Use five simultaneous passes with the rounded credits, leaving untested targets unchanged. The weighted replay skips the earlier short-distance screen. No unhandled case is accepted.

The [fixed integer witnesses](wheel_prices.txt) came from minimizing the sum of useful row credits relative to wheel mass near r=113 by linear programming. Their optimality is unnecessary. The [Python](check_prices.py) and [C++](verify_partners.cpp) computations use different menu generators and recurrence implementations. Both give [the same eight lines](priced_counts.txt), listing b, profile, excluded budget, partner exclusions, singleton exclusions and a reserved zero.

## 2. A separate constraint on simultaneous participation

For any nonempty set Q of prime factors used by a minimal cover, let N(Q) be the rows whose periods are divisible by at least one member. Then

    |N(Q)| ≥ 1 + sum over q in Q of (q−1).

A row meeting several coordinates counts once. This is a local form of the familiar irredundant-cover counting principle. Here is a matching proof. Make q−1 tickets for q, with the rows touching q as neighbours. If the inequality fails, take a smallest nonempty collection of tickets having at most as many neighbours as tickets. Its neighbours can all be matched back to distinct tickets. Otherwise Hall's theorem gives a set of neighbours with too few adjacent tickets. Deleting those tickets leaves a smaller violating collection, since every ticket has a neighbour.

By minimality some exponent escapes all the remaining rows outside that neighbourhood. Let D be their common period. For each selected q, D is coprime to q. On adding jD to the exponent, each row assigned to q can forbid at most one j modulo q. Choose one unblocked residue for each q and combine by CRT. This contradicts coverage.

Take Q to be all used prime factors ≥B for any B≥17. The ordinary rows among the neighbours number at most |Q| because each ordinary period's largest factor is its own prime. The two known Wieferich periods have largest factor 13. Thus the number of additional primes with largest factor ≥B is at least 1+sum(q−2) whenever Q is nonempty. For example all primes from 17 to 113 together require at least 1505 such rows, even if larger coordinates also occur. [CoordinateHall](statements/CoordinateHall.lean) checks both inequalities without search assumptions.

## 3. Pricing arithmetic families

The [second checker](hall_prices.py) uses a separate [integer certificate](hall_prices.txt). These weights may have any nonnegative scale. Multiply the density inequality by 420. Demand is now the sum of position weights and per-row credit is ceil(420 w(d)). The solver that suggested the numbers is outside the proof.

Set a common price x per paid row and nonincreasing prices a(q) ≤ x indexed by largest prime factor q≥17. For smaller factors use x. Require the last price to pay for every order beyond 10000, by comparison with the maximum position weight. Write β(q)=x−a(q). Adding the upper-tail inequalities with coefficients equal to successive increases in β gives

    sum over used q of (q−2) β(q) ≤ sum over paid rows of β(largest factor).

[HallPrices](statements/HallPrices.lean) verifies the sum for arbitrary nonnegative integer increments. Thus after granting Nx, each used q contributes at most

    score(q) = ordinary credit at q + sum of available positive bonuses
               − (q−2) β(q).

A bonus is the positive part of credit minus a(q), counted up to the available multiplicity. Grant all bonuses below 17 and the fixed credits for ordinary 11,13 plus 1093,3511. The ordinary credit at 1093 is zero. Other q can contribute only if used. The checker takes positive scores freely. Its slack is this optimistic total minus demand. Negative slack excludes a profile. Omitting a score bigger than slack is impossible. Forcing a particular last q includes its score even if negative and removes all higher scores. The test also checks that using no high coordinate is impossible in the surviving profiles.

In forced groups the sum of lost bonuses cannot exceed slack. Take the largest bonuses first to bound the required number of rows. To bound periods with more than j suppliers, grant j slots per period, then sort the total remaining bonuses per period. This works separately for one group or pooled across all forced groups. [Partial-data results](hall_partial.txt) use this test.

[Range results](hall_range.txt) extend the final price unchanged through the new budget plus three. Even optional groups can be used. Cap each period at j suppliers temporarily. In group q the loss in the positive part of its score is min(total removed bonuses, positive part of full score). Each exceptional period can restore at most its own removed bonuses and at most this group loss. Sort those optimistic restoration amounts across groups to cover the total loss minus slack. A bound for more suppliers also applies to fewer. At budget 1700 this forces at least 6 periods with five or more suppliers under A, or 37 under B. At 1800 the latter still forces at least 12 repeated short periods. Zero means this check is inconclusive.

**Additional data check.** The [first run](hall_result.txt) leaves seven possible largest factors under B. The [refinement](partial_slots.py) takes the minimum of the prior capacity and an independent size bound. Recompute Φ_d(2) by exact division. From a remaining value uv discard a listed integer u only when the product is exact, gcd(u,v)=1 and 1<u<P², where P is the full prime cutoff. Every possible prime square with prime ≥P stays in v. This needs no primality assertion about u. [Lean](statements/HallPrices.lean) checks this step. Count how many factors P² fit multiplicatively in the remainder. This also uses the full Dorais–Klyve cutoff instead of its 52-bit relaxation. Under B this eliminates 97 and profile 317 at the endpoint.

## Scope and replay

The [replay script](replay.sh) checks the eight threshold calculations with two implementations and compares the endpoint table against a [separate calculation](crosscheck.py) of the three multiplicity rows. It uses the same capacity inputs, phase representatives and mathematical inequalities. The lists of possible largest factors, specific compulsory factors and the wider budget table use the original checker only. All numerical optimization, factor data, program correctness and the application of the mathematical lemmas to the tables remain outside Lean. See [verification](Verification.md) for dependencies and the formal replay.
