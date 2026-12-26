# Checking the schedules

On 26 December 2026 UTC a second run on macOS arm64 with CPython 3.13.12 and Temurin 21.0.13.1+2 used a fresh checkout of [0630d9c](https://github.com/JennySegschneider/Timetabling_and_EVSP/tree/0630d9c7129d57a490b5b74945825e13189de5e0). All 23 upstream Java files were compiled unchanged. The adapter checks trip identity, transfers and remaining charge, then calls the original feasibility routine. All 17 certificates and 102 first-fit control assignments passed. The [16-plan log](charging/java.txt) and [additional seven-hour log](retiming/six-java.txt) matched the first run byte for byte. The [archive comparison](comparison.txt) also reproduced. Gurobi was present only as a compile dependency. We did not rerun its optimizer.

For the appendix cases the adapter supplies the published times instead of the generator times. One appendix plan uses the paper’s wider grid. See [input definitions](charging/README.md#which-timetable-and-constraints) before comparing numbers. Checking an assignment certifies feasibility. The separate resource bounds in the [daytime](charging/) and [overnight](overnight/) notes certify minimality.

Run the first three checks in the [main note](README.md#replay) with assertions enabled. For the Java checks, follow the [dependency instructions](charging/README.md#reproduce), then run the following from the package root with the same shell variable `work` pointing to the directory containing `upstream` and `deps`.

```bash
set -eo pipefail
python3 -B charging/java.py "$work/upstream" "$work/deps" | diff -u charging/java.txt -
python3 -B charging/java.py "$work/upstream" "$work/deps" --plan retiming/plans/code-7h-six.csv --family code --hours 7 --shifts=10,10,10,10,0,0,-5,-5 | diff -u retiming/six-java.txt -
python3 -B -S compare.py "$work/upstream" | diff -u comparison.txt -
python3 -B charging/test.py | diff -u charging/tests.txt -
```

Compiler warnings and Java logging go to standard error. The last test rejects five modified schedules and compares three battery calculations on 6,000 generated chains. These checks use executable arithmetic and explicit schedules. They are independent of the heuristic search and do not constitute a Lean formalization.

## Minimum changes and charging extension

The [new Java replay](tariffs/local-java.txt) covers all twelve schedules in the disruption analysis. The [retiming replay](retiming/local-java.txt) covers three additional schedules and repeats the six-line control. All sixteen runs passed the upstream feasibility routine, as did their 96 heuristic controls. These are 15 additional assignments beyond the original 17. See the commands in [tariffs](tariffs/README.md#replay) and [retiming](retiming/README.md). The Java check only evaluates the supplied times. The paper-grid exceptions reported by the adapter remain outside the stricter Java shift caps.

The [grid screen](retiming/screen.txt) considers 390,625 shift vectors for each timetable. We replayed the exact price and duty checks, schedule audit, and the [comparison of disruption measures](retiming/impact.txt). Surviving the necessary conditions alone does not prove feasibility. The linked schedules establish the matching upper bounds.

The limited-port extension uses its own energy calculation. In addition to the [tick verifier](ports/verify.py), run `python3 -B -S ports/sweep.py` to check the twelve sets of sessions using an independent event sweep over a repeating day. This calculation uses the actual charging times instead of the original battery column.
