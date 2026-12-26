# When changing the timetable saves a bus

The [five-line Aachen example](https://github.com/JennySegschneider/Timetabling_and_EVSP/blob/0630d9c7129d57a490b5b74945825e13189de5e0/README.md#L142-L156) describes 23 buses as optimal after changing departure times. **Exactly 21 buses suffice with every departure unchanged.** The [assignment](charging/plans/five-3h.csv) covers all 170 trips. Even if each line could move independently by up to 30 minutes, 20 buses would be insufficient.

[Check the short proof](Five-lines.md) or run `python3 -I five.py` from this directory. The check uses only the Python standard library. [Independent replay](Verification.md) also covers the authors’ Java implementation.

**On the Aachen benchmark, better assignment alone accounts for most of the opportunity.** In five of six settings the original 347 trips already attain the minimum possible fleet with retiming. The exception is a seven-hour battery with daytime charging. It takes exactly 22 buses at fixed times. A [21-bus schedule](retiming/plans/code-7h-six.csv) keeps the first departure at 05:00 and the last arrival at 01:17 the next day.

These are results for a mathematical model with one hub, round trips including changeovers, identical vehicles, initially full batteries and optional unrestricted linear charging while idle. The full recharge time in the charging experiments is three hours. Some plans require immediate turns or reach zero remaining charge. No claim about operating savings or the present Aachen fleet follows from these optima.

[Stadnichuk, Segschneider, Koster and Walther (2025)](https://doi.org/10.1016/j.ejtl.2025.100168) · [Authors' Java repository](https://github.com/JennySegschneider/Timetabling_and_EVSP/tree/0630d9c7129d57a490b5b74945825e13189de5e0) · [Overnight proof](overnight/) · [Daytime proof](charging/) · [Six-line change](retiming/)

## The 347-trip case

| Daytime charging | Range | Best of 6 direct runs at fixed times | Best archived after allowing shifts | Proved minimum fixed | Proved minimum allowing shifts |
|---|---:|---:|---:|---:|---:|
| No | 3 h | 101 | 100 | **97** | **97** |
| No | 7 h | 42 | 42 | **42** | **42** |
| No | 16 h | 21 | 19 | **19** | **19** |
| Yes | 3 h | 33 | 33 | **31** | **31** |
| Yes | 7 h | 23 | 22 | **22** | **21** |
| Yes | 16 h | 19 | 19 | **19** | **19** |

[Archived comparisons](comparison.txt) use all 71 matching rows in [info_all.csv](https://github.com/JennySegschneider/Timetabling_and_EVSP/blob/0630d9c7129d57a490b5b74945825e13189de5e0/info_all.csv) with eight Aachen lines, 12 steps per hour, 10-minute maximum deviation, the “-” adaptive marker and the indicated battery and charge times. In particular, run 57 reached 22 with daytime charging. [Direct controls](charging/java.txt) are fresh calls to all six first-fit variants. The ordering of ties and archived settings can affect the heuristic. We did not repeat the paper's Gurobi timing comparison. Both the five-minute shifts up to ten minutes in the article and the additional half-headway limits in Java permit the 347-trip optima.

## How to verify a minimum

Each upper bound is a CSV listing every trip with its bus and charge on return. Each lower bound prices a limited resource. Neither requires rerunning the search.

* **No daytime charge.** One set of eight integer prices fits in 72 points per bus and forces 97 on three-hour batteries. Total minutes force 42 at seven hours. A 15-minute interval with 46 additional bus-minutes above the guaranteed 15 simultaneous trips forces 19 at sixteen hours. [Details and independent verification](overnight/).
* **Daytime charge.** Follow the instant each bus would next be full if parked. Each trip consumes a disjoint interval on this time scale. Part of that interval must fall within an audit window, even after retiming. For the five-line example, the guaranteed overlap is at least 17,260 minutes, while 20 buses could supply only 20 × 833 = 16,660. For 347 trips and three-hour batteries the corresponding comparison is 24,961 vs 30 × 826 = 24,780. [Derivation and checks](charging/).
* **Seven-hour case.** The time intervals can be rounded in ten ways that preserve every trip length in suitable units. Enforcing all ten tests helped locate [an alternative schedule](retiming/) changing six lines. The [Java replay](retiming/six-java.txt) accepts 21 buses and 794 transfer opportunities. The best of its six heuristic calls on those same new times used 24.

A further [audit](audit.py) independently checks every contiguous subsequence on each vehicle. For a segment starting at s, ending at t and driving a total d minutes, with B minutes of range and a full charge in 180 minutes, its net drain in units of 1/180 driving minute is (180+B)d − B(t−s). The remaining battery at a return is capacity minus the greatest such drain over segments ending there. Starting any segment at full capacity is optimistic. Equality holds for the segment beginning at the most recent full departure. For overnight-only operation omit the charging terms. [Results](audit.txt) also cover the trip multiset, line offsets and transfer waits.

## The printed timetable

The article's text and the Java generator have 347 trips. Literal use of Appendix A.1 gives 349. We report both. Under the article's shift grid, the printed optima at 3, 7 and 16 hours are 98, 42 and 19 with overnight charging alone. With daytime charging they are 31, 21 and 19. At fixed times the printed timetable requires 20 at 16 hours in either model. Starting only line 3A five minutes earlier suffices for 19. The printed 21-bus, seven-hour solution shifts two 15-minute lines by ten minutes, outside the extra cap in Java. Keep the hybrid case separate.

## Replay

From this directory, Python 3.12 with assertions enabled. Only the last command requires the pinned Java repository as a data source. For generation, direct upstream replay and hashes follow the two proof links above. No commercial solver is required.

```sh
python3 -B -S overnight/check.py | diff -u overnight/verified.txt -
python3 -B -S charging/check.py | diff -u charging/verified.txt -
python3 -B -S audit.py | diff -u audit.txt -
python3 -B -S compare.py "$upstream" | diff -u comparison.txt -
```

Prepared with OpenAI Codex. This package contains new assignments, arguments and verification code. The benchmark and its Java implementation are credited above.
