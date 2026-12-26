# How many primes can cover the same gaps?


These intermediate bounds precede the [joint estimates of 1,525 and 1,606](Supply73.md).

**Erdős problem 11.** A finite cover chooses finitely many odd prime squares and fixed phases so that every positive exponent is spoiled. This is a much stronger requirement than making all the legal subtractions fail for one odd input. We count only base-two Wieferich primes beyond 1093 and 3511.

| External search assumed | Prior lower bound | With several gaps | With short distances | With two order caps |
|---|---:|---:|---:|---:|
| [Dorais–Klyve](https://cs.uwaterloo.ca/journals/JIS/VOL14/Klyve/klyve3.html), 6.7 × 10^15 | 1,361 | 1,383 | 1,384 | **1,385** |
| [PrimeGrid](https://www.primegrid.com/forum_thread.php?id=10037), 2^64 | 1,406 | 1,436 | 1,438 | **1,439** |

All columns also use our [Cunningham audit](Verification.md) and the [independently checked capacities from the Cassidy project](Verification.md), with source attribution. The prime searches are alternative assumptions and were not rerun. The first three columns show successive relaxations before applying the caps on orders 2,044 and 2,190. The final numbers are lower bounds, with no known examples attaining them.

**The penultimate column forces a common factor.** In a minimal cover attaining a bound in that column, the largest prime factor of any participating period would have to be 73. Of the additional primes, 208–210 in the first scenario or 233–234 in the second must have orders divisible by 73. Every one of these primes is 1 modulo 146. The following counts within that group are simultaneous lower bounds, with nested ranges.

| If the cover has exactly | Smaller than | Required within the 73 group |
|---|---:|---:|
| 1,384 under Dorais–Klyve | 2^60 / 2^68 / 2^104 | 16 / 25 / 34 |
| 1,438 under PrimeGrid | 2^72 / 2^80 / 2^128 | 23 / 28 / 34 |

The first cutoff in the preliminary PrimeGrid case would require at least 23 such primes between 2^64 and 2^72. These constraints refer to **equality before applying the final caps**. A larger cover could evade them. If redundant rows are present, take a minimal subcover first. At equality this cannot remove any additional Wieferich prime.

## Eliminating those cases

Write d for the exact order. A qualifying prime has order d both modulo p and modulo p². Hence p² divides 2ᵈ−1, and p is coprime to 2ʲ−1 at every smaller positive j. Remove earlier factors and split the remainder into coprime pieces. A piece smaller than 2¹⁰⁴ cannot supply the square of a prime at least 2⁵². In each other piece, the product of the distinct supplier squares fits inside the piece. [Order73.lean](statements/Order73.lean) verifies the necessary integer identities and inequalities, including the coprimality checks. It gives at most five suppliers at d = 73 × 28 and at most two at d = 73 × 30. [Axioms](Order73.txt).

For the smaller search cutoff these caps replace 6 and 4 by 5 and 2. For the larger cutoff they replace 5 and 3 by 5 and 2. All other allowances are unchanged. Under both sets of assumptions the [complete budget scan](tight_layers.txt) leaves no surviving possibility through the penultimate bound. The [separate check](tight_check.txt) tests the same endpoints, allowing unused earlier slots and asserting an empty set of survivors. Consequently at least 1,385 or 1,439 additional Wieferich primes are needed, respectively. No order cap on the cover as a whole is imposed.

## A three-position example

Suppose 73 is the last prime coordinate. One residue can get help from the ordinary prime 73. Suppose the other 72 residues have just 144 further primes between them. If the preceding sieve leaves 5% of positions open, is that enough?

Take three consecutive surviving positions in the common ordering below. Each of 72 residues needs three hits, giving 216 demands. With 144 suppliers, at least 72 hits must reuse a supplier. A prime used twice forces its square to divide a number determined by the distance between the two positions. A prime used three times costs at least twice and we can charge it to all three pairs. Across the three pairs the average sum of distances is 20 + 20 + 40 = 80. With each square costing at least 128 bits we can finance at most 73 × 80 / 128 = 45.625 reuses on average. This contradicts 72. The argument does not require the 144 suppliers to be distributed evenly.

## The common ordering

For each prime p its row has period the order of 2 modulo p². Choose a prime r. Separate the rows whose periods are divisible by r. Let D be a common period of the other rows coprime to r, for instance the product of their periods. Suppose those other rows leave K holes per D positions, a fraction G=K/D. Allow F of the separated rows for free and let h be the number of remaining rows, each supplied by a different prime at least 2^b.

List in increasing order all nonnegative x such that **rx** is a hole. Multiplication by r permutes the positions modulo D. If K is positive, the list satisfies X(i+K)=X(i)+D. For each listed x consider the r positions

    rx + jD,   0 ≤ j < r.

They are holes in all r residues. Each separated row can help at most one j, independent of x. At least r−F distinct paid rows must help each x. When one row helps at x and y with x<y, the j is the same. Subtracting gives a period dividing r(y−x), so p² divides 2^[r(y−x)]−1. This reasoning also handles periods divisible by r².

## One supplier per residue

If a residue has only one supplier with period rt, every one of its lifts must hit. The [shared-hole argument](Verification.md#recurrence-for-the-last-prime-factor) gives t dividing D and puts every hole in one class modulo t. Let M be the least common multiple of these t for the additional singleton suppliers. Then GM ≤ 1.

For a Wieferich supplier the order modulo p itself is rt, so p cannot divide 2^M−1. All the supplier squares divide the single quotient

    (2^(rM)−1)/(2^M−1) < 2^((r−1)M+1).

Thus 2b times their number is at most (r−1)M by integrality. With r−1 such suppliers and b=64 this gives **G ≤ 1/128**, or at least 99.21875% already covered. The ordinary residue and the exceptional prime-search hypothesis matter. This threshold does not apply to arbitrary layers.

## Any number of suppliers

Take m consecutive holes in the common ordering. The paid rows must provide at least m(r−F) hits. Beyond the first use of each row, count pairs of served holes. A row used k times has at most k choose 2 reuses in this upper estimate since k−1 ≤ k(k−1)/2 for k ≥ 1. The product of all prime squares shared at a pair of distance d divides 2^(rd)−1. The pair therefore contributes at most rd/(2b).

Average over K successive starting indices. The mean distance at lag j is exactly jD/K by telescoping. The sum of the lags over pairs is (m³−m)/6. Consequently for every positive integer m,

    12 b G [m(r−F) − h] ≤ r(m³−m).                              (1)

This also holds for zero holes. No independence assumption on positions or primes enters. Taking m just above the mean number of rows per residue makes the constraint nontrivial. Taking several m avoids guessing which one works.

**Weighting prime size.** For B>b let l count the h paid primes below 2^B. Count the same pairs first for all h rows at b bits per prime, then for the h−l larger rows at B−b extra bits each. The latter may grant the l smaller rows for free, so their demand is at least m(r−F−l). The two charges together still fit in rd bits per pair. Rearranging gives

    12 G {B[m(r−F) − h] − (B−b)(m−1)l} ≤ r(m³−m).               (2)

This is the source of the requirements on small primes. A negative bracket is harmless.

**Short distances.** For 17 ≤ r ≤ 97 prime and 1 ≤ d ≤ r we checked that all available additional orders dividing rd, with largest prime factor r, have total capacity C satisfying 2bC ≤ (r+1)(d−1). These are finite checks because rd ≤ 9409. For d>r the same inequality follows from rd ≤ (r+1)(d−1). Replacing the pair charge in (1) gives

    G {12 b [m(r−F) − h] + 3(r+1)m(m−1)} ≤ (r+1)(m³−m).        (3)

Use (2) and (3) separately. We have not assumed the short-distance discount applies also to the larger-prime surcharge.

## How the numbers were checked

Use the [earlier four initial profiles and gap recurrence](Verification.md#recurrence-for-the-last-prime-factor) and the [Cassidy join](Verification.md). Keep all virtual long orders. Reduce to a minimal cover. At its last prime factor r at least r rows use that coordinate. For r>13 at most one is ordinary and neither known exception has this largest factor. The code allows that ordinary row whenever possible. The same inequalities allow the known exceptions at 13 in F. The first three primes can be granted freely in the initial profiles. They have no effect on a larger final coordinate. The initial bound alone excludes a largest factor at most seven.

For every possible split of the budget between earlier and final groups, use the earlier lower bound g on G. A strict violation at g in (1), (2) or (3) persists at larger G since it requires a positive coefficient. Apply these tests only to the final group. The ordinary recurrence handles all previous groups. Both programs check m=2 through 10 for exclusion and through 20 for the size constraints. The first program scans all budgets and solves (2) by integer division. The second pads unused earlier slots, tests the two sides of the threshold, enumerates the possible counts l directly and uses a separate calculation of the projected capacities. Both use the same audited inputs. The counts of surviving tests are counts of options in this relaxation.

* [C++ calculation](hole_layers.cpp) · [inputs](hole_layers.py) · [output](hole_layers.txt)
* [Python verification](hole_check.py) · [output](hole_check.txt)

The Lean proof begins from actual prime rows and the finite-cover hypothesis. [JointSupply](statements/JointSupply.lean) proves the geometric quotient bound. [HolePairs](statements/HolePairs.lean) proves the lifting, shared divisor, two charges and finite count. [HoleAverage](statements/HoleAverage.lean) sums the distances. [HoleTheorem](statements/HoleTheorem.lean) constructs the ordered periodic sequence and proves the combined theorem allHoles, the 1/128 corollary and the 146 congruence. For (1) set a=t=0. For (2) set a=B−b, t=0. For (3) set a=0, t=1 and supply shortCap. Here t is a Lean flag. The computer search, input certificates, numerical shortCap checks and reported endpoints remain outside Lean. Axiom reports accompany each module.

## Where this runs out

The same divisibility geometry cannot on its own exclude arbitrarily long abstract schedules. If all periods are at least N and each occurs at most c times, then at most c floor(L/N) rows can have periods dividing L. Indeed each distinct such period d gives a different positive integer L/d ≤ L/N. [HoleLimit](statements/HoleLimit.lean) checks that when 4Bc ≤ N, even charging 2B bits for every such row takes at most L/2. This leaves room in both the pair test at L=rd and the singleton test at L=rM. A fixed bounded short-distance table is empty for large enough N.

The [exact-cover construction in Theorem 5 of Filaseta, Ford, Konyagin, Pomerance and Yu](https://people.math.sc.edu/filaseta/papers/FFKPYcoverings.pdf#page=20) permits arbitrarily large N with c=N^o(1). For any fixed B, such schedules eventually satisfy these size tests. This says nothing about the existence of the required primes. It identifies the missing step. A general contradiction must exploit which periods really occur, or some further constraint beyond the available bit count. The two order-specific caps exploit exactly this distinction.

[Verification and assumptions](Verification.md) · [Distinct and repeated orders](OrderGroups.md)
