# Extending the search to a(15)

The [audit](audit.txt) covers all 80 parts. The [Lean log](lean.log) records the certificate checks. The [previous release](https://doi.org/10.5281/zenodo.25367277) supplies the earlier results.

Let N = 218243035014578023 and T = 2196376850869726373. The [previous Lean statements](../lean/Results.lean) give success through N conditional on Census14 and an unconditional failure through exponent 15 at T. Any earlier failure above N also fails the first 14 tests. Thus rerun the [14-exponent search](../METHODS.md) for all 989,066,907,927,574,174 odd centres in [N+2,T). Check each emitted candidate with exponents 1 through 15. The [Lean reduction](pilot/Next.lean) also handles an earlier discovered endpoint.

* A, B and C partition the small-prime search by rank using the original cutoffs of 40000, 450 and 65. Each worker takes a disjoint residue class of tuple indices. A has 24 workers by index, B and C each have 12. These partitions span the full interval and overlap in centres.
* H has 32 contiguous odd-centre ranges. Each includes its own preceding 8192 odd positions for generating events. Only centres in the assigned half-open interval count. Total event counts include those guard regions.
* The separate census builds CRT progressions in ascending order. It counts positions after removing those before N+2, checks period and origin moments modulo 2^64, and independently counts large-prime events and their index sums. Matching counts cannot exclude shared errors. Search coverage is a hypothesis outside Lean.

## Replay

From this directory run the following with GCC C++20, Python 3.10+ and SymPy. The search skips completed logs. To rerun from scratch work in a fresh copy with an empty logs directory. Preserve interrupted .partial files outside logs before restarting their worker.

```sh
bash build.sh
build/census > build/check.txt
cmp build/check.txt census.txt
for c in A B C H; do python3 run.py "$c" & done
wait
python3 test_audit.py
python3 audit.py
```

The optional help_high.py runs alongside the four workers and allocates unstarted H segments to idle workers. The ordinary run does not require it. Use python3 audit.py --partial for progress. The full audit checks headers, every completed segment, printed small witnesses, high page ordering and census totals, then factors remainders and independently checks prime factors before producing candidates.csv. An exponent of zero in this file encodes a failure of all 15 positive exponents. It does not refer to a test at exponent zero.

For Lean verification first compile the original sources through Results into the original lean directory with Lean and mathlib 4.35.0. From the repository’s lean directory use the following in a fresh checkout with the matching mathlib cache.

```sh
lake update
lake exe cache get
lake env bash compile.sh Pratt Rare Basic Coverage Small Construct $(cat parts7.txt parts14.txt) Finish Results
python3 ../A15/proofs.py
lake env bash ../A15/compile.sh
```

Only entries before the first failure are required for the conditional minimum proof. The coverage premise says every failure through 14 strictly between N and the proposed endpoint belongs to the cleared list. No completeness assertion is introduced as an axiom.

## Stronger classification

In addition to certifying a success through 15, each proof block marks every candidate as either cleared by a positive exponent through 14 or a member of the explicit exception list with a success at 15. Extra.lean verifies the obstructions at each of those exceptions. Minimum15.lean combines the blocks and includes conditional classification consequences. Read the theorems for exact endpoints and quantifiers. Run python3 verify15.py for the standard-library arithmetic check. It checks successes, the earlier endpoints and equality of lists. The factorization audit and Lean classification additionally address earliest successes. Set PROOF_JOBS=1 for serial compilation on small systems.

Shards own exclusive .partial files. During the cloud run two extra workers started the last long tasks while other workers were finishing. An ascending worker encountering a reservation stops rather than overwriting it. Only a complete log with a valid terminal row, census comparison and full audit is admissible.
