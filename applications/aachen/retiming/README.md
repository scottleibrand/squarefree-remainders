# How many lines must change to save a bus?

With seven hours of driving per full charge and three hours to recharge, 22 buses are necessary and sufficient at the original times on either input. The [lower bound across shifts](../charging/) excludes 20. The four minimum-change 21-bus schedules keep the original beginning and end of service. Their transfers and assignments were checked with the original Java code. They include immediate turns and zero remaining energy.

| Timetable and allowed moves | Lines changed | Minimum number of changed lines | Best direct heuristic on the same times | Verification |
|---|---|---|---:|---|
| 347, Java limits and paper waits | [14, 16, 24 +10 and 13B −5](../tariffs/plans/code-7h-strict4.csv) | **4 exactly** | 23 | [801 transfers](../tariffs/upstream-code.txt) |
| 347, article grid | [13A and 13B −10](../tariffs/plans/code-7h-paper2.csv) | **2 exactly** | 23 | [798 transfers](../tariffs/upstream-code.txt) |
| 349, article grid | [14, 16, 24 +10 and 13A, 13B −10](plans/table-7h-paper-five.csv) | **5 exactly** | 23 | [798 transfers](table-7h-paper-five-java.txt) |
| 349, Java limits and paper waits | [14, 16, 46, 24 +10 and 13A, 13B −5](../tariffs/plans/table-7h-strict6.csv) | **6 exactly** | 23 | [794 transfers](../tariffs/upstream.txt) |

The [two-interval proof of five](FIVE.md) fits on paper. It also shows that ±5 alone cannot reach 21 on the printed data. A change to a whole line moves every one of its departures. The objective here counts changed lines regardless of their frequency or shift magnitude. The two- and five-line article-grid examples move 15-minute lines by ten minutes. The Java assignment checker accepts the resulting trips, while its timetable search would disallow those shifts. The two-line assignment translates as a whole five minutes later to give [a maximum move of five minutes on 347 trips](../tariffs/plans/code-7h-radius5.csv), with service from 05:05 instead of 05:00. Zero is impossible at 21 buses, proving five the least maximum move. For 349 trips the corresponding minimum is ten minutes.

The [two four-line extremes](../tariffs/) are now certified by number of departures moved and total absolute minutes. The [first schedule search](verified.txt) also found solutions moving [six](six-java.txt) or [five lines](code-7h-five-java.txt) under both rules and [three](code-7h-paper-three-java.txt) under the article rules on 347 trips. The [newer schedules](../tariffs/duties.txt) settle the minimum counts.

## Checking the other lower bounds

[screen.py](screen.py) loops over all 390,625 shifts on each timetable in the order 14, 16, 46, 24, 3A, 3B, 13A, 13B. The base grid is ±10 in steps of five. Both models require the waits for 14 to 24, 16 to 24 and 24 to 14 to be at most 15 minutes. These are the three pairs whose destination has period 30. The article uses a minimum of five minutes as well. Java allows zero but caps shifts at half a headway. The test relaxes the remaining transfer restrictions, so any exclusion holds with the full restrictions. Each saved assignment was checked separately against all 31 eligible pairs.

For each shift we sum the unavoidable virtual load in a short [list of intervals](windows.json), using the [formula](FIVE.md). A phase of −1 denotes unrounded times multiplied by 7. The intervals were selected by greedily covering exclusions among overloaded shifts around the beginning and end of the busy part of the day. Their selection affects the strength of the bound only. The second stage uses [verified trip prices](../tariffs/). Each surviving vector is a possibility to check. Neither screen establishes feasibility.

In the [output](screen.txt), all 3 or fewer changes on 347 trips under the Java limits fail, including the wider Java wait rule. Allowing the printed moves on 347 trips leaves three two-line possibilities. On 349 trips both rules together leave five unexcluded possibilities, each changing at least six lines. The 349-trip minimum under the article rule alone follows from the short proof above. Some of these difficult cases [admit fractional solutions](../tariffs/verified.txt). A mix of bus schedules of total weight at most 21 covering each trip to weight at least one blocks every proof based purely on nonnegative additive trip prices, even when the mixture itself cannot operate as a fleet.

## A discrete strengthening of the resource test

The [virtual jobs](../charging/#a-short-proof-of-the-lower-bounds) are disjoint intervals on each bus. Seven hours of range makes the virtual duration 10d/7 for a d-minute trip. Multiply time by seven. For any **common** integer q from 0 to 9, replace every virtual instant t by floor((t+q)/10). This monotone map preserves nonoverlap and, because the scaled job lengths are multiples of ten, changes each duration to exactly d. Release and deadline become floor((7s+q)/10) and floor((7(s+d+180)+q)/10). Every feasible plan passes each of these ten integer tests. The rounded schedules may be different for each q.

The [patch](phase.patch) adds these necessary conditions to the seven-hour witness search. For each q we pick a cutoff b and sum the minimum amounts of every remaining job that must run before b. For any bus let v be the later of its current virtual time and the next release. The rounded room before b is at most max(0,b−floor((v+q)/10)). If aggregate room falls short for any phase we can reject the branch. The heuristic also uses the smallest remaining slack as a ranking term. An exhausted beam proves nothing. Only the independent checks of the resulting duties, together with the separate lower bound, certify the claimed minimum.

## Replay

Python 3.12 with assertions. Only regeneration of the plans requires GNU patch and GCC 14.2. For the optional Java replays follow the [charging instructions](../charging/#reproduce).

```sh
python3 -B -S ../tariffs/duties.py | diff -u ../tariffs/duties.txt -
python3 -B -S five.py | diff -u five.txt -
python3 -B -S screen.py | diff -u screen.txt -
python3 -B -S replay.py --verify-only | diff -u verified.txt -
python3 -B -S replay.py | diff -u verified.txt -

check_plan() {
  python3 -B ../charging/java.py "$work/upstream" "$work/deps" \
    --plan "plans/$1.csv" --family "${1%%-*}" --hours 7 --shifts="$2" "${@:3}"
}
python3 -B -S ../tariffs/duties.py --java "$work/upstream" "$work/deps"
check_plan code-7h-six 10,10,10,10,0,0,-5,-5
check_plan code-7h-five 10,10,0,10,0,0,-5,-5
check_plan code-7h-paper-three 0,0,10,0,0,0,-10,-10 --paper-grid
check_plan table-7h-paper-five 10,10,0,10,0,0,-10,-10 --paper-grid
```

Use Bash for the optional Java calls. The [CSV checks](verified.txt) and [independent segment audit](../audit.txt) use Python's standard library.
