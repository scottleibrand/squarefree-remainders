# Inputs and verification for the order bounds

## Three levels of evidence

1. Run `python3 independent.py` with SymPy to scan primes through 2²³ and check all relative phases for 9, 25 and 49. This also computes the two distinct-order bounds conditional on larger external prime searches. The elementary order argument is in [OrderGroups.md](OrderGroups.md). The small-class test is exhaustive over 420 phase pairs after translation.
2. To reproduce the budgeted bounds and three individual schedule exclusions, use the [Cunningham tables](https://homes.cerias.purdue.edu/~ssw/cun/). Only the table with SHA-256 `5a917968983744c9eaba595a553b4867952e06ee1ad78eb5dc30c8cb3d278670` is accepted. Use Bash, C++17 with 128-bit integers, Python 3.12 with assertions, NumPy, SymPy and the 64-bit Linux or macOS python-flint 0.9.0 binary wheel with its bundled FLINT library. Run in an isolated environment.
3. For the formal implications, use elan, Lean and Mathlib 4.35.0. The [archive](OrdersLean.zip) contains the ordered sources for 357 modules including dependencies. The files under statements are copies for browsing.

~~~sh
python3 -m pip install numpy sympy python-flint==0.9.0
curl -fsSL https://homes.cerias.purdue.edu/~ssw/cun/pmain1126a.txt -o cun.txt
bash replay.sh cun.txt
lake exe cache get
bash replay.sh --lean
~~~

The numerical script creates a temporary working copy and compares outputs with the checked logs. [independent.py](independent.py) computes cyclotomic sizes by Möbius inversion and enumerates every multiplicity with exact fractions. It checks the same rounded conclusions as [order_groups.py](order_groups.py), which uses a recurrence with directed rounding and only the extremal choices. Both share the same capacity inputs. In [exact.txt](exact.txt) the bracketed numbers are the minimum N without orders of multiplicity above k, then the lower bounds on the number of such orders at the earlier lower endpoint (1,525 or 1,606), 1,650 and 1,800. Columns before the brackets are bit cutoff, k and two fees in millionths.

## Arithmetic behind the bounds

For an ordinary odd prime p the order modulo p² is p times the order e modulo p. Above 4096 the sum of the reciprocal periods is at most 1/192 + 4/945. For e² ≤ 4p, the primes of order e have product at most 2ᵉ−1, hence number at most e/12. Bound each 1/(pe) using p ≥ max(4096,e²/4), then sum up to 128 and beyond. For e² > 4p use 1/(2p√p). Spread each such charge over the 15 odd numbers ending at p. At most eight primes occur in any 15 consecutive odd numbers here, by excluding multiples of 3 and 5. Summing the resulting decreasing weights, or using [the formal tail estimate](statements/SetbackMass.lean), gives 4/945.

A prime of exact order d modulo p divides the cyclotomic value Φ_d(2). If that order persists modulo p² then its square divides this value, since it cannot divide any earlier factor. [check_cycles.py](check_cycles.py) reconstructs the values by exact division. It checks all 1,227 rows from 2 to 1,228, including the known repeated prime 1093. [more_cycles.py](more_cycles.py) checks another 305 complete rows through 1,650. Unresolved rows retain their size allowances. The [1,666 calculation](reverse_schedule.txt) excludes this additional period. The primality checks use FLINT is_prime and an additional [APRCL check](apr_check.py) for the 65–256 bit factors.

For d through 2,200, [capacities.py](cassidy/capacities.py) removes factors through 10⁷ and splits coprime components where possible. Any remaining prime divisor has exact order d since it exceeds d. An additional supplier consumes at least the square of the search cutoff. A nonsquare component must also leave a cofactor greater than 10⁷ after removing squares. When this cofactor is small enough, the program tests every candidate congruent to 1 modulo lcm(2,d), rejecting impossible square products by modular tests and checking survivors exactly. See the [capacity digests](cassidy/independent.txt). From 2,201 through 5,000 use the primitive bit bound alone. Longer periods are charged directly in the fee inequality.

## Recurrence for the last prime factor

1. Start with the hits from 9, 25 and 49, of periods 6, 20 and 21. Missing patterns can be added at arbitrary phases for an upper bound on coverage. Translation fixes the first phase. Enumerating the other 420 choices gives four different tables of useful weights. For a period d write $z=\gcd(420,d)$. If the largest number of initial holes in one class modulo z is C, a row can cover at most $Cz/(420d)$ of all exponents usefully. This follows by counting compatible classes modulo the least common multiple. Charge remaining rows with largest prime factor at most 7 against these holes first.
2. Process larger prime factors r in increasing order. If g is a lower bound on the previous uncovered fraction, and $w_i$ are upper bounds on useful weights in this group, the next lower bound is

$$\max\left(0,\ g-\frac1r\sum_i\min(g,rw_i)\right).$$

   To justify this even when the actual gap exceeds g, set aside the rows with $rw_i\ge g$. If their number j is at least r the result is trivial. Otherwise at least $1-j/r$ of the previous gap survives those rows. Subtract the remaining weights in full. [Lean recurrence](statements/LayerSurvival.lean)

3. Track a lower bound for each budget of additional primes. Try all splits between prior groups and the new group, always giving a group its largest available weights. A relaxation can offer extra rows. Include the ordinary row at each eligible prime and both known exceptions at 13. Use the primitive capacity at each d through 10,000. For every group permit unlimited longer periods at weight $1/10001$ each. The computation rounds weights up and remaining fractions down at scale $10^{12}$.
4. In a minimal cover take the largest prime factor r of any period. Deleting the rows involving r must leave a gap. Its lifts require at least r rows since each such row can hit only one residue modulo r. At most one ordinary prime can have largest factor r in its period, since an ordinary period is p times a divisor of p−1. The two known exceptions have largest factor 13. Hence r ≤ N+3. Apply the [distance inequalities](HoleWindows.md) only at this final step. This calculation uses a separate 10,000 cutoff and does not require the exclusion of 1,666.

The C++ and Python threshold tests share the capacity inputs. The second tests 1,383 and 1,384 or 1,437 and 1,438 directly, and reports the remaining possibilities in the relaxation. Both include short-distance checks. [HoleTheorem](statements/HoleTheorem.lean) proves the general implications. The search for 73 as the only surviving largest factor and the exact endpoint counts remain numerical checks outside Lean.

The second pass adds `--tight` to [the C++ input generator](hole_layers.py) and [the Python test](hole_check.py). The two [formal caps](statements/Order73.lean) apply to both search scenarios, since each excludes additional primes below 2⁵². The first program scans the full budgets through 1,384 and 1,438. The second tests those endpoints with padding. The archive includes the five distance modules and Order73 with their axiom logs. Neither program proves that a covering exists at any budget.

## Joint bounds

The [joint calculation](Supply73.md) uses a further 875 complete rows through 6,000. The same FLINT library checks these factors, with APRCL above 64 bits. The Python search and C++ verifier share input data and mathematical assumptions. The verifier reconstructs the gaps and checks 392 branches and 9,326 disjoint groups. The group bounds compare several periods acting on the same set of open positions. The earlier [distance calculation](HoleWindows.md) is retained to explain the intermediate bounds.

## Weighted thresholds

Read [the latest proof](JointCoordinates.md) after the layer recurrence. The C++ and Python checks agree on the exclusions for all eight profiles. The linked formal sources cover the individual inequalities, including Hall matching and the price sum. The range estimates and order-family lists are computational. The 1,650 example in the older fee calculation is now excluded under PrimeGrid.

## Scope and credit

[OrderGroups.lean](statements/OrderGroups.lean) checks the quotient and wheel inequalities and the fee algebra. [LayerSurvival.lean](statements/LayerSurvival.lean) supports the capped loss argument. [ReverseSchedule.lean](statements/ReverseSchedule.lean) supplies the implications behind the individual exclusions. The external searches, capacity computations, enumeration of phases, numerical recurrences and their combination into the table are outside Lean.

The search inputs are the [Dorais–Klyve paper](https://cs.uwaterloo.ca/journals/JIS/VOL14/Klyve/klyve3.html) and the [PrimeGrid report](https://www.primegrid.com/forum_thread.php?id=10037), also summarized by [MathWorld](https://mathworld.wolfram.com/WieferichPrime.html). For the largest-coordinate argument and capacity screen see Eliott Cassidy’s project, particularly the [coordinate note](https://github.com/eliottcassidy2000/math/blob/efc4edd7f5cd04225245fb3fe9608650141f8fc2/05-knowledge/results/erdos11_largest_coordinate_372_20261211.md) and [wheel calculation](https://github.com/eliottcassidy2000/math/blob/efc4edd7f5cd04225245fb3fe9608650141f8fc2/05-knowledge/results/slack_seminar_erdos11_power_of_two_kernel_wheel_20261211.md). This package contains a separate implementation and regenerates the capacities from integers.
