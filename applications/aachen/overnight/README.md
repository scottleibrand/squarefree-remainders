# Exact minimum with overnight charging only

**The original 347 trips need exactly 97 buses at three hours of range, 42 at seven hours and 19 at sixteen hours.** None of these three optima requires changing the timetable. The result holds even against arbitrary line shifts up to 30 minutes in either direction, so imposing passenger transfer rules or a five-minute grid cannot improve it. Each trip is a round trip from the common hub. A bus starts full. During the day only driving consumes charge, at one minute of range per minute driven. There is no replenishment between trips.

[Study](https://doi.org/10.1016/j.ejtl.2025.100168) · [Code defining the 347 trips](https://github.com/JennySegschneider/Timetabling_and_EVSP/blob/0630d9c7129d57a490b5b74945825e13189de5e0/src/main/java/data/ScheduleGenerator.java#L71-L81) · [Line parameters](https://github.com/JennySegschneider/Timetabling_and_EVSP/blob/0630d9c7129d57a490b5b74945825e13189de5e0/src/main/java/data/ScheduleGenerator.java#L94-L131)

| Input | 3 hours | 7 hours | 16 hours |
|---|---:|---:|---:|
| Code, 347 trips | [97](plans/code-3h.csv) | [42](plans/code-7h.csv) | [19](plans/code-16h.csv) |
| Printed timetable, 349 trips | [98](plans/table-3h.csv) | [42](plans/table-7h.csv) | [20](plans/table-16h.csv) |
| Printed, shifts allowed | 98 | 42 | [19](plans/table-16h-early.csv) |

The two-trip difference matters. Appendix Table A.1 gives 05:27 to 00:42 for line 3A and a last departure at 19:31 for 13A. The source gives 05:37 to a cutoff at 00:41 for 3A and a cutoff at 19:29 for 13A. In each case the Java loop advances by 15 minutes until the next trip would exceed the cutoff. The code therefore produces 77 and 50 trips on those lines, the printed table 78 and 51. All other lines agree. Neither set of times is claimed to describe the current transit service.

## Why fewer buses are impossible

### Three hours

Charge each trip points depending only on its duration. If no legal bus can collect more than 72 points, dividing the timetable's total by 72 and rounding up proves a lower bound. This is the same fractional price reasoning as in a packing or cutting-stock dual. Prices are common to every possible route. They ignore timing, so a bound survives retiming.

| Minutes | 24 | 30 | 37 | 40 | 60 | 95 | 111 | 130 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| Points | 8 | 12 | 15 | 16 | 24 | 40 | 45 | 56 |
| Code trips | 50 | 49 | 78 | 77 | 28 | 35 | 15 | 15 |
| Printed trips | 51 | 49 | 78 | 78 | 28 | 35 | 15 | 15 |

At most one trip can exceed 90 minutes. With a 130-, 111- or 95-minute trip the remaining time is 50, 69 or 85 minutes. The best smaller trips give respectively 16, 27 or 32 more points. With none of those three long trips the maximum is 72. To verify these four numbers start at zero and compute the maximum for each allowance up to 180, trying each affordable smaller trip plus the best value for the remaining minutes, or zero. The [checker](check.py) also performs the calculation over **all** eight lengths.

For the code, 6,977 points exceed 96 × 72 = 6,912. For the table, 7,001 points exceed 97 × 72 = 6,984. The witness schedules reach both bounds. Simply dividing driving time by capacity gives only 96 and 97.

### Seven hours

Total driving time is 17,256 minutes from the code, 17,320 from the table. Both exceed 41 × 420 = 17,220. There are explicit schedules with 42 buses. The distinction between the exact timetable and the study's rounded hours matters for this calculation.

### Sixteen hours, any charging policy and gasoline

During continuous midday service a line of duration d and headway h always has at least floor(d/h) simultaneous trips. It has one additional trip for d mod h minutes after each departure. The floors total 15. To get a stronger bound, consider the actual departure of line 16 nominally at 10:02. Its extra trip lasts 51 minutes. Start a 15-minute observation at the first line 14 departure at or after this instant. That wait is at most 30 minutes. The whole observation therefore fits within those 51 minutes.

Line 16 contributes 15 additional bus-minutes, line 14 contributes 5 and lines 3A, 3B and 13A contribute 10, 7 and 9 in **every** such 15-minute window. This gives 46 additional bus-minutes where three additional buses could supply only 45. At some time at least 15 + 4 = **19** buses must be in service. The checker verifies that all line spans include the required midday interval and preceding trips even with arbitrary real shifts up to 30 minutes. A 19-bus overnight assignment is also feasible with optional daytime charging or no energy limit.

On the unshifted printed timetable 20 trips are in progress at minute 512 (08:32). Starting only 3A five minutes earlier permits 19 buses. The study's named transfer constraints involve lines 14, 16 and 24, whose times are unchanged. The Java transfer check accepts the shifted plan too.

## Reproduction and discovery

[make.py](make.py) builds the plans. At three hours it instantiates duration patterns found by solving a small integer covering problem over the 96 maximal patterns. Two surplus 24-minute slots in the printed case are unused. At seven hours it places the longest remaining trip on the least loaded bus and swaps durations until all loads fit. In either case it assigns the actual departure times and repairs conflicts by swapping two equal-length trips on the same line. At sixteen hours it sends each new departure to an available bus with the least driving so far. All algorithmic choices affect how an assignment was found. None enters the proof that no better one exists.

From this directory with Python 3.12, standard library only, assertions on. The first command checks the saved schedules without rewriting them. The second checks deterministic regeneration into a temporary directory.

```sh
python3 -B -S check.py | diff -u verified.txt -
out=$(mktemp -d)
python3 -B -S -c 'import sys, make; make.run(make.Path(sys.argv[1]))' "$out" | diff -u build.txt -
diff -r plans "$out"
```

[Checks](verified.txt) · [Construction](build.txt). The schedules include every trip once, sorted within each bus. Times are integer minutes since midnight, continuing past 1,440. The last column is remaining driving time. The model allows zero remaining range and back-to-back trips. It abstracts away charging infrastructure, financial cost, driver scheduling and reserve margins. Reaching a mathematical minimum is not a recommendation for operating service.

To repeat only the optional pattern discovery, use [discovery.py](discovery.py) with SciPy 1.18.1 and NumPy 2.5.5. [One run](discovery.txt) reproduced the profiles used here. Each eight-digit string gives trip multiplicities in decreasing order of duration. Solutions of the auxiliary problem need not be unique. The reusable price row comes from scaling a fractional dual for the code case by 72. It already suffices for the printed variant.
