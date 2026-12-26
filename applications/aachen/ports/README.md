# How many simultaneous charging ports would be necessary?

**Eight ports suffice for each of the twelve [21-bus assignments](../tariffs/plans/), and seven are impossible for any 21-bus assignment under the conditions below.** For instance, immediately plugging in every returning bus until full or until its next departure would reach 19 simultaneous sessions on [the four-line, five-minute plan](../tariffs/plans/code-7h-radius5-four.csv). [Its alternative charging timetable](sessions/code-7h-radius5-four.csv) serves exactly the same trips with a peak of eight. This is a comparison between two modeled charging policies.

## What changed

This sensitivity analysis adds a shared port limit and daily repetition to the [seven-hour Aachen model](../charging/). All buses still return to one hub on every trip. The same hub and fast rate apply during all gaps, **including overnight**. The original study assumes sufficient opportunity-charging capacity. Its description of existing overnight infrastructure does not establish these fast-charging conditions in Aachen.

Every bus repeats its duty every 24 hours, full by the next day's first departure. A charger restores a full battery in 180 minutes. A bus can wait before plugging in, can disconnect before full, and uses at most one uninterrupted session per gap. There is no separate connection or repositioning time, shared power limit, charging taper, degradation or delay allowance. Some sessions last just one minute. Some buses reach zero and turn immediately. The proof concerns the specified idealized capacity question. It cannot justify purchasing equipment or deploying these schedules.

## Why seven cannot suffice

The battery holds 1,260 units. Driving consumes three units per minute. A charger supplies seven per minute.

Consider the 810 minutes from 07:21 through 20:51, leaving 630 minutes outside. Across the 347 trips of the Java timetable, at least 14,071 driving minutes fall in this window irrespective of any common shift of each line up to ten minutes either way. To verify, take each line separately, sum the lengths of all its trips intersected with the window, and minimize the sum over its allowed shifts. The eight minima in generator order are 2,560, 1,495, 1,728, 1,552, 2,160, 1,998, 1,161 and 1,417. Testing every integer minute suffices even for continuous shifts because each overlap is piecewise linear with integer breakpoints. Ignoring transfers can only reduce this lower bound.

Inside this window at most 21 × 810 − 14,071 bus-minutes are available for charging. Outside it seven ports can supply at most 7 × 630 charger-minutes. The total energy recoverable is at most

    7 × (21 × 810 − 14,071 + 7 × 630) = 51,443 units.

Daily driving consumes 3 × 17,256 = 51,768 units. A repeating plan must replace that energy. The daily shortfall is at least 325 units, even allowing interrupted sessions. For the 349-trip table the window requires 14,095 driving minutes and the corresponding daily shortfall is at least 685. This argument depends on recurring service. A single isolated day with initially full batteries and no requirement to restore their charge is a different question.

## Why eight suffice

[Each CSV](sessions/) lists charging intervals on the corresponding fixed bus duties. Trip numbers start at one within each bus. Start and duration are in sevenths of a minute from midnight. A session following the last trip may extend into the following day. Treat intervals as half-open. Port identities are interchangeable, so assigning any free port when a session starts is sufficient. The verifier first checks the underlying route schedule and then recomputes energy from the new charging sessions. The original CSV battery column describes immediate charging. Those values are superseded here. The verifier checks every periodic tick modulo 10,080 across midnight, capacity, available idle time, and the daily return to full.

Use the standard library, with [the output](verified.txt) as a comparison.

```sh
python3 -B -S verify.py | diff -u verified.txt -
```

[Optional discovery](search.py) uses OR-Tools CP-SAT 9.14.6206 and one worker to choose integer session starts and lengths. A cumulative constraint caps simultaneous sessions across two copies of the day. This only finds assignments. The independent verifier certifies them, and the window argument rules out every smaller number of ports.

```sh
python3 -B search.py new-sessions
```
