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
