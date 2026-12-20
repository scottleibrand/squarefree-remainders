# Verification record, 19 December 2026

The combined result is `LocalLaw.checked_distribution` in `lean/AtomRound.lean`. Its proof uses the externally attributed non-Wieferich prime result. The final source archive was built with Lean 4.35.0 and Mathlib v4.35.0. A fresh extraction compiled 351 source modules with warnings treated as errors. Each of 205 axiom reports used only a subset of `propext`, `Classical.choice` and `Quot.sound`.

The following exports were separately accepted by six checker programs distributed with Lean. Times in seconds refer to the indicated exports. Each row of the checker table had exit status 0 in all three runs.

| Target | Export bytes | SHA-256 |
|---|---:|---|
| Unconditional positive-threshold theorem | 567830171 | `9971cf2c7d8117838e502d02c6cc8bf4094ce1e3116bfdba5a8d98e6e9d57a73` |
| Distribution before graph and bin refinements | 596821081 | `ee8c6e291c8a62b18c7dab59082213a5ac03bf762b283339311c6ee128cfa677` |
| Combined theorem and audit | 598202849 | `6b619bb7f65a57e303928f2155cf7f0469f1cf796e60e61743d847d8834ed7b0` |

| Checker | First | Second | Combined |
|---|---:|---:|---:|
| leanchecker | 149.0 | 186.5 | 154.7 |
| lean4lean | 179.0 | 220.3 | 183.8 |
| nanoda_bin | 60.6 | 66.8 | 64.6 |
| leanchecker-paranoid | 178.1 | 210.8 | 186.6 |
| con-leche | 39.0 | 59.3 | 64.7 |
| con-ron | 23.4 | 34.0 | 40.3 |

The final con-ron replay accepted 79,494 declarations. The programs inspect one Lean formalization. Their agreement cannot detect a mismatch between the formal statement and intended question. The source files, all replay scripts and the audit targets are identical to those used for the combined replay. Documentation was updated afterward.

## Scope of assurance

Lean proves convergence for the indicated normalized counts, the criterion at zero, the positive-threshold result, the inclusion-exclusion identity, the prime-power digit criterion, and the validity of the analytical and rounded bin bounds. The separate Python and C++ implementations generate the numerical histograms. Program execution, the state compression and the timings require separate checks. The figures in `bounds.csv` are computational consequences.

In the accompanying repository, `python3 verify.py --large` tests the histograms against direct enumeration for small cutoffs, a translation-based algorithm through 31, 205 general examples, and algebraic checks through 37. The retained output is `verification.txt`. For the 23 thresholds at cutoff 13 an additional exact-rational computation confirmed that the rounded upper cost exceeds the rational one by less than one unit in the last place. The displayed percentages in all 92 rows were checked against the numerator and denominator columns. The release also includes the histogram programs and their tables.
