# When does changing a bus timetable actually save a bus?

On the published Aachen benchmark, **assignment alone suffices for 31 buses at three hours of range**. The best of six direct runs of the authors' Java heuristics on the fixed 347-trip timetable used 33. Even allowing every line to shift continuously by up to half an hour, 30 is impossible in this model.

At seven hours of range the distinction changes. Fixed departures require **22** buses. Shifting the lines on the paper's five-minute grid permits **21**, and 20 is impossible. We also tested the times printed in the article's appendix separately. The same two conclusions hold.

These are optima for a published planning model. An operator would need its own energy, depot, charging, reserve and staffing constraints before using a roster. No fleet or cost saving in Aachen is implied.

## Results anyone can check

| Input | Trips | Range | Best direct Java control, fixed | Simple lower bound, fixed | Certified minimum, fixed | With paper shifts |
|---|---:|---:|---:|---:|---:|---:|
| Repository example | 170 | 3 h | 24 | 20 | 21 | 21 |
| Java generator | 347 | 3 h | 33 | 29 | 31 | 31 |
| Table A.1 | 349 | 3 h | 34 | 29 | 31 | 31 |
| Java generator | 347 | 7 h | 23 | 21 | 22 | 21 |
| Table A.1 | 349 | 7 h | 24 | 21 | 22 | 21 |
| Java generator | 347 | 16 h | 19 | 19 | 19 | [19](../overnight/) |
| Table A.1 | 349 | 16 h | 20 | 20 | 20 | [19](../overnight/) |

* [All nine charging plans](plans/) give every assignment, absolute minutes since midnight, and remaining driving minutes. A bus's rows are chronological. The overnight-only plan with 19 buses after shifting line 3A five minutes early also works with opportunity charging.
* [Integer checks](verified.txt) include the lower bounds, coverage, battery, transfers, time between turns and overnight slack. [Independent controls](tests.txt) include an ordinary physical energy-window bound. For each interval of length L, driving time x per bus obeys x ≤ B + (L−x) B/180 for a B-minute battery. The simple column takes the better of the simultaneous-trip count and this bound. At 16 h peak overlap alone is tight.
* [Java replay](java.txt) compiles all 23 original Java sources and calls their actual generator, charge calculations, transfer code, six first-fit methods and `BinPacking.test_feasability` (upstream spelling). All 16 plans, including seven [overnight](../overnight/plans/) plans, and all 96 direct heuristic controls passed the authors' check. The direct controls use identical departure times within each comparison. The 16 h cases are useful negative controls where straightforward first fit already reaches the fixed optimum.
* These direct runs are distinct from the archived [info_all.csv](https://github.com/JennySegschneider/Timetabling_and_EVSP/blob/0630d9c7129d57a490b5b74945825e13189de5e0/info_all.csv) experiments that search timetables. For example, row with Run 57 already gets 22 at 7 h after retiming. We did not rerun their Gurobi timetabling master. The [upstream five-line illustration](https://github.com/JennySegschneider/Timetabling_and_EVSP/tree/0630d9c7129d57a490b5b74945825e13189de5e0#example-output) calls 23 optimal. The unchanged 170 trips admit [21](plans/five-3h.csv). The heuristic result and the unrestricted model optimum answer different questions.

## Which timetable and constraints?

Stadnichuk, Segschneider, Koster & Walther, [*Integrated optimization of timetabling and Electric Vehicle Scheduling*](https://doi.org/10.1016/j.ejtl.2025.100168), EURO Journal on Transportation and Logistics 14 (2025), sections 5.1 and 6.1 and Table A.1. [Source snapshot](https://github.com/JennySegschneider/Timetabling_and_EVSP/tree/0630d9c7129d57a490b5b74945825e13189de5e0/src/main/java).

* The eight lines are adapted AVV round trips. The text and Java source yield 347 trips. In `ScheduleGenerator.roundtrips_Aachen`, 3A starts at 05:37 with a 24:41 cutoff, yielding a final departure at 24:37. Table A.1 gives 05:27 through 24:42. Line 13A has a 19:29 cutoff in Java, yielding 19:16, versus 19:31 in the table. At 15-minute headways these two changes yield 349 trips. We use the literal appendix times in the table variant, with both endpoints included. The five-line example uses the first five generator lines.
* Every trip starts and ends at the same hub. Its duration includes changeover. No separate deadhead, setup or minimum layover is imposed. A vehicle can return and immediately leave. No driver or duty length rule is in this model. Every bus starts full and can charge the entire idle time between trips, with sufficient chargers and a three-hour full recharge in all three range settings. The battery may reach zero. We impose no terminal reserve. We also check that the same bus could refill before its first trip the following day at this modeled rate. This check uses no measured overnight infrastructure data.
* The 347-trip [3 h certificate](plans/code-3h.csv) happens to have at least one minute between trips and at least one driving minute remaining after each trip. Some other certificates reach zero on either measure. The numbers are sensitive to provisions for disruption and spare capacity.
* The paper allows common shifts of each line by 0, ±5 or ±10 minutes. The Java generator additionally caps each line at half its headway, effectively ±5 on 15-minute lines. Line order is 14, 16, 46, 24, 3A, 3B, 13A, 13B. The [347-trip 7 h plan](plans/code-7h-shift.csv) uses shifts (+10,+10,+10,+10,−5,0,−5,−5), satisfying both grids. The [349-trip plan](plans/table-7h-paper.csv) uses (+10,+10,+10,+10,0,0,−10,−10), satisfying the article's grid. The last two shifts exceed the Java cap. This second plan establishes no upper bound of 21 for the combination of appendix trips and stricter Java caps. Both shifted days still begin at 05:00.
* We verify the paper's 5–15 minute transfers 14→24, 16→24, 24→14 in the common operating period. All three lines move together by ten minutes in both shifted 7 h plans. The three transfer waits remain 14, 7 and 11 minutes. We separately run Java's generated 0–15 minute transfer tests on all applicable arrivals using the original operational window. There are 31 line pairs, 801 applicable arrivals originally, 797 in the shifted Java case and 794 in the shifted appendix case.

## A short proof of the lower bounds

The idea is to bound the **same** resource from both sides. Each line must consume a certain amount, regardless of the chosen phase. Each bus has only so much to give. The useful resource here is a derived scheduling interval.

Use minutes. Let B be the driving range and R = 180 the recharge time. A trip starts at s, lasts d, and returns at s+d. Track F, the time by which the vehicle would next be full if parked. For physically compatible trips, after each trip

    F_new = max(s,F) + d(1 + R/B).

Indeed, at departure the outstanding charging time is max(0,F−s). Driving d minutes adds dR/B of charging debt. The vehicle can finish the trip exactly when F_new ≤ s+d+R. Therefore each feasible bus induces **nonoverlapping virtual jobs** of length p = d(1+R/B) with release s and deadline s+d+R. The virtual times are accounting devices. The real bus may drive before F. The converse also requires physical non-overlap, which is checked directly in the CSV.

Fix a virtual window [a,b]. Each job must overlap this window by at least

    max(0, min(p, b-a, s+p-a, b-(s+d+R-p))).

This is the smaller overlap obtained by placing the job as early or as late as possible, the familiar [energetic reasoning](https://albanderrien.fr/files/2013_CPDP_AlbanDerrien_Characterization.pdf) bound. Sum the amounts over each line at a **single common shift for that line**, then take its minimum over allowed shifts. A bus can contribute at most b−a, since its jobs cannot overlap. Sum the line minima, divide by b−a and round up. Ignoring inter-line transfer constraints when minimizing each line only weakens this lower bound.

| Input and range | Window | Unshifted sum / per-bus limit | Independent continuous ±30 min line shifts |
|---|---|---:|---:|
| Five lines, 3 h | [540,1373] | 17,390 / 833 | 17,260 / 833 |
| Java, 3 h | [511,1337] | 25,317 / 826 | 24,961 / 826 |
| Table, 3 h | [511,1337] | 25,323 / 826 | 25,001 / 826 |
| Java, 7 h | [465,1366] | 132,683 / 6,307 | 130,204 / 6,307 |
| Table, 7 h | [465,1366] | 132,860 / 6,307 | 130,444 / 6,307 |

At 7 h multiply times by 7, making virtual lengths exactly 10d. At 3 h use whole minutes. These windows are longer than any job's release-to-deadline span. Each overlap is piecewise linear in shift with all corners at integral ticks, since the increasing and decreasing ramps have a plateau between them. The sum on each line reaches a minimum at a breakpoint or an endpoint. The checker tests all such ticks in ±30 minutes, a superset of both grids. This argument assumes the line's full trip list travels with the shift, as in `Busline.shiftStarttime`. Removing journeys at the day boundary would change the problem.

For example, the shifted three-hour Java minima in generator order are 4626, 2768, 3202, 2736, 3656, 3369, 2070 and 2534. Their sum 24,961 exceeds 30 × 826 = 24,780. A reader can check these eight quantities without replaying the search.

## How the schedules were found

[build.py](build.py) supplies deterministic successful settings to [search.cpp](search.cpp). The search keeps a bounded set of candidate assignments, tracking each vehicle's return and full-recharge times. Equivalent states ignore bus identities. For some cases it schedules trips in reverse and then converts the result back. Reversal preserves feasibility since on every consecutive subchain the total driving charge consumed minus the charge available in interior gaps must fit in one battery. Iterating the capped battery equation gives exactly these inequalities in either direction.

For the hardest instances, a backward dynamic program computes each vehicle's maximum future window price. A partial assignment is impossible if the vehicle maxima cannot add up to the remaining price. Some candidates also face group availability checks. Among simultaneous future trips, those requiring return by e and a full-charge timestamp by f must have at least that many distinct vehicles with both qualifications. These checks help choose a plan. The lower bounds above are independent of search performance, random seeds and beam width. The saved recipes reflect exploration. Their replay time would understate discovery costs.

## Reproduce

From this folder, using Python 3.10+ with its standard library, run

```sh
python3 -B check.py
python3 -B test.py
python3 -B build.py
```

The first verifies the submitted schedules and all integer bounds. The second rejects five corruptions and tests 6,000 chains against physical, virtual and time-reversed calculations. The third compiles C++17 in a temporary directory and checks the regenerated schedules byte for byte. Tested with Python 3.12.14 and GCC 14.2. [Replay output](rebuilt.txt).

For optional direct replay on a machine with Git, curl and JDK 21, place the public dependencies outside this repository. The original project references Gurobi, so its published Java artifact is on the compilation classpath. The replay never invokes its solver. The dependency checksums are pinned in [deps.sha256](deps.sha256).

```sh
set -eu
work=$(mktemp -d)
git clone --quiet https://github.com/JennySegschneider/Timetabling_and_EVSP.git "$work/upstream"
git -C "$work/upstream" checkout --quiet --detach 0630d9c7129d57a490b5b74945825e13189de5e0
mkdir "$work/deps"
while read -r path; do
  curl -fsSL "https://repo.maven.apache.org/maven2/$path" -o "$work/deps/${path##*/}"
done < dependencies.txt
python3 -B java.py "$work/upstream" "$work/deps"
```

Use `--charging-only` if the companion overnight plans are absent. For a standalone candidate, use

```sh
python3 -B java.py "$work/upstream" "$work/deps" \
  --plan plans/code-7h-shift.csv --family code --hours 7 \
  --shifts=10,10,10,10,-5,0,-5,-5
```

Choose `--family table` for the appendix. Add `--paper-grid` only when testing the article's wider grid. Use `--overnight-only` for a single plan that receives no daytime charge. The script writes configuration and logs in a temporary directory. No upstream source changes are needed.
