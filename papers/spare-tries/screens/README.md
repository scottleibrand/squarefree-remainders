# Finite hypotheses for the 14-position bound

A position e is hit by p if n and 2^e agree modulo p². For odd n between 2^L and 2^H (both endpoints excluded), count positions 1 through L. Each row in the [table](../README.md) uses two bounds.

* For primes 3 through 97, count the **union of positions** hit. The first five bounds are the joint checks. For L = 78, at most 24 first hits plus 12 + 3 + 3 repeats are possible.
* For primes 101 through 229, count **active primes**. A prime in this group can hit at most once here. The first five bounds use the subset screens. For the final band, if 23 of 25 were active, at least one of three disjoint teams of seven would be fully active. The horizon check excludes this possibility up to 2^83.

Subtract both bounds from L. In every case at least 14 positions remain. For larger n the direct count in the first 83 positions works without computation. The Lean implications in HorizonLimit and HorizonRows take the searches as hypotheses. The separate lower boundary for the graph uses the reported search through 2^64.

## Audit the saved outputs

Use Python 3.10+ with assertions enabled in this directory.

```sh
python3 size_check.py size_jobs.txt | diff -u size_result.txt -
python3 joint_jobs.py joint_results.txt
```

The first auditor enumerates subsets in each of two alternating prime groups to check that every configuration exceeding the bound contains a searched subset. The second checks completeness of the classes of placements for 3, 5 and 7 and the high-band team design. These audits check the jobs and counts. To check the searches themselves, rebuild the executables.

## Full arithmetic replay

Run with Bash and a C++17 compiler supporting 128-bit integers. This can take substantial time. Keep assertions enabled. The programs use two implementations of the Chinese remainder theorem to enumerate assignments within the indicated input bands.

```bash
set -eo pipefail
D=$(mktemp -d)
trap 'rm -rf "$D"' EXIT
python3 size_sets.py > "$D/design"
for src in size_band size_cross joint_windows joint_replay; do
  g++ -std=c++17 -O3 "$src.cpp" -o "$D/$src"
done
for src in size_band size_cross; do
  "$D/$src" < "$D/design" > "$D/$src.log"
done
python3 size_check.py size_jobs.txt "$D/size_band.log" "$D/size_cross.log" | diff -u size_result.txt -
python3 joint_jobs.py > "$D/jobs"
xargs -n6 "$D/joint_windows" < "$D/jobs" > "$D/results"
diff -u joint_results.txt "$D/results"
"$D/joint_replay" < "$D/jobs" | diff -u <(cut -d' ' -f1-7,11 "$D/results") -
bash joint_high.sh
bash horizon83.sh | diff -u horizon83.txt -
```

The publication check audited the saved earlier outputs and independently ran both implementations of the extended 78–83 screen. The previous bands retain the original computational evidence.

## Simultaneous checks used in Limits

Run from this directory with C++17, Python 3.10+ and SymPy installed.

```sh
python3 simultaneous/check_list.py | diff -u simultaneous/verified_recovery.txt -
bash simultaneous/replay.sh
```

The first command independently checks the [596 witnesses](simultaneous/recovered.txt), including the count of active primes, the maximum coverage and each first success. It cannot show that the list is complete.

The second command builds the schedule, checks its coverage over all subsets of 25 primes, then runs two enumeration programs for the four bands starting at 64, 66, 69 and 72. It compares every job and checks the output against [the saved statistics](simultaneous/verified.txt). It also compares the full set from the first band with the witness list. The publication check ran the first enumeration program for these four bands and separately checked the list. The design file includes later bands for which this release makes no computational claim.
