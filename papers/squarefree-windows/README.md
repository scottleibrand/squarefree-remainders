# Smaller upper bounds for OEIS A377587 at 18 and 19

For an odd integer n > 1, try subtracting 2, 4, 8, … until the remainder is positive and squarefree. [OEIS A377587](https://oeis.org/A377587) asks for the least n for which the first k attempts all fail. Two explicit inputs give the following upper bounds.

| k | Upper bound on a(k) | First successful subtraction for this input |
|---:|---:|---:|
| 18 | 223017588458225161538135083 | 2¹⁹ |
| 19 | 458131698095400953288132771 | 2²⁰ |

[Alexander Richard Towell’s evidence](https://github.com/queelius/lefttosolve-ledger/tree/5b0e5993a7b59708c8e89e779e55c2e3f8564c04/evidence/erdos11-a377587) gives 515708506729544668942859993 as a common upper bound. The new bounds are smaller by 56.76% and 11.16%, respectively. This comparison concerns positive exponents only. Towell’s witness also handles exponent zero.

Both inputs eventually succeed. Their minimality remains open here, as does [Erdős problem 11](https://www.erdosproblems.com/11).

## Checking the certificates

For each row, read the following primes from left to right, starting at exponent 1. At position j, the square of the listed prime divides n − 2ʲ. For example, the first input minus 2 is divisible by 13². All 37 remainders are positive.

~~~
18   13 17   5 3 47 31 137 109 11  3 29 23 19 61 37  3  7 107
19    3 37 359 7 31 29   3  17 11 23 43  5  3 13 89 53 19 103 3
~~~

The next remainders factor into distinct primes.

~~~
223017588458225161538135083 − 2¹⁹ = 5 × 11 × 6529 × 367060391 × 1691968348171
458131698095400953288132771 − 2²⁰ = 5 × 31 × 353 × 8373054886144584726073
~~~

[Records.lean](lean/Records.lean) proves the divisibilities, primality, factorizations and strict improvements. [Results.lean](lean/Results.lean) proves that each minimum exists and satisfies its bound. The [companion note](Covers.md) asks how few distinct primes can account for an entire run of failures.

## Replay both notes

Use Python 3.10 or later with assertions enabled, Bash and elan. From this directory, with the pinned Lean and Mathlib 4.35.0 project, run

~~~sh
lake exe cache get
lake env bash replay.sh --kernel
~~~

[check.py](check.py) also runs on its own with Python’s standard library. It finds the 37 divisors and reconstructs all seven cover witnesses byte for byte. [replay.sh](replay.sh) compiles the nine modules in a fresh directory, checks eight axiom reports and optionally runs leanchecker. See the [verification log](replay.txt). The Lean proofs check the witnesses directly and do not assume the Python calculations.

Research and verification with OpenAI Codex. [Apache 2.0](LICENSE).
