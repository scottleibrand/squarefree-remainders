# Which lines have to move?

On the published [Aachen electric bus benchmark](../charging/), **21 buses suffice when four of the eight lines move by just five minutes each**. Lines 14 and 24 leave five minutes later and 13A and 13B five minutes earlier. The first and last service times stay unchanged. With the same timetable the authors' six direct heuristics each used at least 24 buses.

These results concern the seven-hour range, three-hour recharge, unlimited opportunity charging model. The original times require 22 buses. The [resource bound](../charging/#a-short-proof-of-the-lower-bounds) rules out 20 even with wider shifts. The [grid enumeration](../retiming/) and [price checks](verified.txt) establish minimum numbers of lines changed. The following assignments meet those bounds. Bold numbers are minima for the indicated measure and rule set.

| Trips and allowed shifts | Changed lines | Trips moved | Sum of absolute departure changes | Best direct Java control | Verified plan |
|---|---:|---:|---:|---:|---|
| 347, at most five minutes | **4** | 162 | 810 min | 24 | [14, 24 +5 and 13A, 13B −5](plans/code-7h-radius5-four.csv) |
| 347, Java caps | **4** | **93** | 780 min | 24 | [14, 24 +10 and 16, 46 +5](plans/code-7h-strict4-frontier.csv) |
| 347, Java caps | **4** | 127 | **710 min** | 24 | [14, 24 +5 and 46 +10 and 13B −5](plans/code-7h-strict4-minutes.csv) |
| 347, article grid | **2** | **64** | **640 min** | 24 | [46 +10 and 13B −10](plans/code-7h-paper2-fewest.csv) |
| 349, article grid | **5** | **142** | **1345 min** | 23 | [14, 16, 24 +10, 46 +5 and 13B −10](plans/table-7h-paper5-fewest.csv) |
| 349, Java caps | **6** | **193** | **1430 min** | 23 | [14, 16, 46, 24 +10 and 13A, 13B −5](plans/table-7h-strict6.csv) |

The article permits ±10 in steps of five on every line. Java additionally limits shifts to half a headway. Both article-grid solutions exceed that cap on 13B. Applying the Java caps to Table A.1 is a sensitivity test. All six plans keep both endpoints, pass the three 5–15 minute paper transfers and pass every generated 0–15 minute transfer in the operational window. The assignments have immediate turns and may exhaust a battery. They establish benchmark feasibility under the [stated assumptions](../charging/#which-timetable-and-constraints). They offer no operational reserve guarantee.

[Every tradeoff between number of trips moved and total movement](../retiming/impact.txt) follows from the same screen. For each eligible shift vector remaining after the exclusions, sum the number of departures on changed lines and the absolute minutes moved over every departure. Remove every pair weakly worse in both coordinates and strictly worse in at least one. The surviving pairs for the 347-trip Java case are (93,780) and (127,710) under either interpretation of the transfers. The first improves on the [previous 93-trip example](plans/code-7h-strict4-fewest.csv) by 150 minutes. For the 347-trip article case and both 349-trip cases, one pair wins on both measures. A verified assignment meets each of these pairs, so the frontier is exact despite using a relaxation. The 347-trip restriction to five-minute moves alone is a separate question. Its minimum number of departures moved lies between 142 and 162. On the 349-trip paper grid the sum of shifts counting each line once lies between 40 and 45 minutes.

[impact.py](../retiming/impact.py) obtains its upper bounds from the saved 21-bus schedules. Use [duties.py](duties.py) and [audit.py](../audit.py) to verify feasibility. The [summary](duties.txt) includes all 12 schedules here.

Two alternatives shift only lines 13A and 13B. Moving [both ten minutes earlier](plans/code-7h-paper2.csv) keeps their relative timing. Moving [13A five minutes and 13B ten minutes earlier](plans/code-7h-paper2-line-minutes.csv) minimizes the sum of absolute shifts counting each line once, at 15 minutes. Both move 99 trips. The 64-trip solution in the table minimizes disruption counting each departure separately.

The files include three further comparisons. [Another four-line plan](plans/code-7h-strict4.csv) varies the set of affected lines. Translating the two-line plan with equal shifts five minutes later yields [a plan within Java's cap](plans/code-7h-radius5.csv) at the cost of shifting both endpoints. [An eight-line appendix plan](plans/table-7h-strict8.csv) reaches a second tight price bound. See the [independent checks](plans.txt) and Java replays for [the five-minute plan and earlier 93-trip schedule](extra-java.txt), [the improved 93-trip schedule](frontier-java.txt), [minimum departure-minutes](minutes-java.txt), [347-trip article-grid plans](paper-java.txt), [349-trip article grid](table-paper-java.txt), [other 347-trip plans](upstream-code.txt) and [other 349-trip plans](upstream.txt). The controls use identical shifted departures within each comparison. They are direct assignment runs, distinct from re-optimizing the timetable.

## What single-bus prices can establish

Fix a timetable. A trip's price is a nonnegative integer used only to count required service. If a bus can collect at most M and all trip prices sum to more than 21M, a 21-bus solution is impossible. [The price file](prices.json) excludes 23 shift vectors, including every surviving three-line Java candidate and eight of the thirteen remaining appendix candidates under Java caps. The last record excludes the only 349-trip article-grid candidate below 1,345 departure-minutes after the window tests and the other prices. The checker returns the exact keys using `certified()`. Grid eligibility and completeness are checked separately in [the shift screen](../retiming/).

Sort all trips by departure, duration and line name, and index them from zero. A full battery has 1,260 ticks. Driving costs three ticks per minute and waiting gains seven per minute up to capacity. For each trip and charge level, maximize remaining price over skipping or taking the trip. Taking it jumps to the first nonoverlapping departure. This integer dynamic program checks the exact maximum on one bus in [check.py](check.py), independently of the search.

A [fractional mixture](mixtures.json) attaches an integer weight to each feasible bus route and divides by a common scale. Every trip receives at least one unit and the total is at most 21 units. Multiplying the one-bus inequality by these weights shows that **no choice of nonnegative additive prices can exclude that timetable**. There are twelve such certificates. The five surviving strict appendix candidates all pass this test. A fractional mixture alone leaves integer feasibility open.

For the three [tight prices](tight.json), the per-bus maxima are 99,854 and 764,720 for the appendix examples and 385,445 for the minimum-minute Java example. The sums equal 21 times those values. Thus any 21-bus solution must use only routes attaining the maximum. All three have actual integer solutions above. On the six-line case, the original fractional mixture assigns about 1.289 units to routes containing at least two of trips 233, 249 and 259. An exact partition can assign at most one such bus. [Additional rational mixtures](branches.json) satisfy this cut or either side of requiring trips 233 and 259 on the same bus versus different buses. This explains the pivot from exclusion to construction.

## How the schedules were found

1. Represent the feasible routes by a [zero-suppressed decision diagram](generate.py). At each trip a bus may skip or take it. Merge identical suffix choices and bypass forced skips. For the three tight timetables keep only maximum-price paths. The other searches retain every feasible path. The diagrams have about 60,000 to 105,000 nodes.
2. Give route R weight exp(sum of wᵢ for i in R). Sum those weights over paths to get Z. Fit w by minimizing 21 log Z − sum of wᵢ. Its gradient is 21 times each trip's probability under this distribution minus one. [One backward and one forward pass](paths.cpp) evaluate both on the diagram. This gives a guide to finding enough paths through scarce trips. The floating-point fit is never a certificate.
3. Advance all 21 buses one trip at a time, taking the trip on exactly one bus. Keep at most 1,500 distinct multisets of suffix nodes, ranking them by the product of remaining path-weight sums with a small random perturbation. Reject states missing an attainable trip or forcing two buses onto the same trip. Test both time directions and several weight multipliers. Reversal preserves feasibility because each contiguous group of trips must cost at most a full charge plus the charge gained in its internal gaps. Reversing a group preserves both quantities. A failed beam is inconclusive.
4. For the improved 93-trip schedule, two 347-trip article-grid cases and the 349-trip article-grid case, look 48 decisions ahead. At each future job estimate the mean and variance of its service count assuming independent weighted suffixes. Subtract half the squared deviation of the mean from one divided by the variance plus 0.1, summed over these jobs. The four schedules use this additional score. It does not affect the validity checks.
5. Check the final CSV against the original departures, transfers and exact charge equations. Run the upstream assignment checker and six control algorithms on the same times.

[find.py](find.py) and [separate.cpp](separate.cpp) show a separate price search. Begin with the rounded interval prices from the [phase test](../retiming/). For a chosen window and phase, use a small linear program to perturb those prices, sometimes grouping central trips by duration. For every possible forced trip, a forward and backward battery pass finds a high-price feasible path through it. Add violated path constraints and repeat. Round candidate prices and verify them exactly. A full per-trip search can also recover a mixture from the dual weights, by rounding up if space permits or solving a tight subsystem over the rationals. The stored witnesses stand on their own even if a different solver version follows a different search trajectory.

## Replay

Python 3.12 and its standard library suffice to check the preserved results.

```sh
python3 -B -S check.py | diff -u verified.txt -
python3 -B -S plans.py | diff -u plans.txt -
python3 -B -S duties.py | diff -u duties.txt -
python3 -B -S ../retiming/impact.py | diff -u ../retiming/impact.txt -
```

For optional discovery runs we used GCC 14.2, NumPy 2.3.5 and one BLAS thread. The cached [weights](weights.json) suffice for schedule regeneration. Refitting uses SciPy 1.17.0. Price search uses highspy 1.16.1, with SciPy and SymPy 1.14.0 for exact reconstruction of a mixture without slack. Numerical trajectories can vary across machines.

```sh
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
python3 -B generate.py | diff -u generation.txt -
python3 -B generate.py --fit --case code-7h-radius5-four
python3 -B find.py --index 14
python3 -B find.py --bank mixtures --index 4
```

For Java, follow [the checkout and dependency setup](../charging/#reproduce), then use Bash.

```bash
replay_schedule() {
  python3 -B ../charging/java.py "$work/upstream" "$work/deps" \
    --plan "plans/$1.csv" --family "${1%%-*}" --hours 7 --shifts="$2" "${@:3}"
}
replay_schedule code-7h-radius5-four 5,0,0,5,0,0,-5,-5
replay_schedule code-7h-strict4-frontier 10,5,5,10,0,0,0,0
replay_schedule code-7h-strict4-fewest 10,10,10,10,0,0,0,0
replay_schedule code-7h-strict4-minutes 5,0,10,5,0,0,0,-5
replay_schedule code-7h-paper2-fewest 0,0,10,0,0,0,0,-10 --paper-grid
replay_schedule code-7h-paper2-line-minutes 0,0,0,0,0,0,-5,-10 --paper-grid
replay_schedule table-7h-paper5-fewest 10,10,5,10,0,0,0,-10 --paper-grid
replay_schedule code-7h-paper2 0,0,0,0,0,0,-10,-10 --paper-grid
replay_schedule code-7h-strict4 10,10,0,10,0,0,0,-5
replay_schedule code-7h-radius5 5,5,5,5,5,5,-5,-5
replay_schedule table-7h-strict6 10,10,10,10,0,0,-5,-5
replay_schedule table-7h-strict8 10,10,10,10,5,-5,-5,-5
```
