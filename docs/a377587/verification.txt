# Reproducing v1.2.0

See [A15](A15/README.md) for the additional interval, its CSV and certificate replay. Quick check from the repository root with `python3 A15/verify15.py`. The remaining instructions cover the original searches.

# Reproduction from the research directory

Python 3.10 or newer is sufficient for the first two commands. The full audit also uses SymPy. All newly generated primality certificates are checked by the Lean kernel. The independent fast Python check uses the twelve-base bound of Sorenson and Webster, Strong pseudoprimes to twelve prime bases, Math. Comp. 86 (2017), 985–1003.

```sh
python3 verify.py
python3 search/compare_lists.py
bash search/audit.sh
```

The audit reads every emitted row, checks the expected parameter ranges, coverage page order, totals and unsigned moments. It reconstructs the exclusion CSVs and refuses to change an existing CSV on disagreement. The recorded candidate totals are regression targets. A missing witness or additional full failure causes an error.

## Lean 4.35.0 with mathlib v4.35.0

Use elan and the supplied toolchain and lakefile. From lean/ run the following.

```sh
lake update
lake exe cache get
lake env bash replay.sh
```

The replay uses a fresh directory for compiled objects and treats warnings as errors. The generated sources are included. To regenerate them with SymPy, run generate.py, small.py, lists.py 7, lists.py 14 and long.py with Python in this order. Results.lean expresses the precise statements. Finish.lean defines the two assumptions. Printing the axioms alone does not display theorem parameters. The C++ enumerations are external evidence.

## New sweeps

Use GCC 14.2 or another suitable C++20 compiler. The native binaries should be built locally. The optional permutation search uses GMP and its C++ headers. In search/ run the following.

```sh
bash build.sh
python3 route_check.py build
bash rerun.sh 7
bash rerun.sh 14
bash construct/run.sh
```

The search scripts write to fresh directories. The reconstruction ran branches concurrently on a shared Intel Xeon Platinum 8573C VM with four CPU equivalents. The two A shards for 14 are disjoint by the prime-tuple enumeration index. Timings are per-process elapsed times under varying load. The search is substantially more expensive than the checks of existing evidence. Use the archived cutoffs to reproduce counts. The focused example replay uses the five recorded slot assignments. For wider exploration see construct/focus.py --help. The Python permutation implementation is a readable reference for small inputs. For large inputs use the C++ implementation.

The original replay proposal is packaged separately. The comparison baseline search/bench/kerr.cpp is the unmodified Git blob 2876716e05992a8b83fb389d9c75459207d6a5c0 in QuantQJ/palomar-oeis-a377587 at b423f48f6c183580a912643d3f411be97e530702. License file search/bench/Kerr-LICENSE.txt accompanies it.

For the research interval variant, use `bash search/tests.sh` to compile three builds and run the boundary and mask checks. It reuses the PR's four-mark filter and restores the modular inverse path. The comparison executable comes from the pinned public reference. This tool is separate from the exhaustive sweeps. The PR benchmark driver expects both C++17 files in one directory, as in the A377587-replay/computation folder of the private backup.

The evidence files res7.log and the corresponding odd-range report record the first compilation of the generated lists. Other reports cover specific modules. Search logs contain wall times and include repeated integers with different witness assignments. Constructed examples were recomputed in nine fixed prime families and five known assignments. The original broad search for those five assignments was not repeated. This restriction does not affect either minimum.
