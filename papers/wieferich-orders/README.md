# Wieferich orders in finite covers for Erdős problem 11

Could a fixed finite set of odd prime squares block every power of two? For each prime p choose at most one exponent class modulo the order of 2 modulo p². A cover must hit every positive exponent. Equivalently we may prescribe a single input residue n modulo each p² by the Chinese remainder theorem so that for every j some p² divides n − 2ʲ.

A cover would obstruct squarefree representations for a whole arithmetic progression of odd inputs. An isolated failure of [Erdős problem 11](https://www.erdosproblems.com/11) need not arise this way. These results neither rule out all finite covers nor exhibit one.

## Distinct and repeated periods

A base-two Wieferich prime satisfies 2^(p−1) ≡ 1 modulo p². For such a prime the order modulo p² equals the order modulo p. Count **only the additional Wieferich primes**, excluding 1093 and 3511, and call their number N. Different primes can have the same order.

| Requirement | [Dorais–Klyve](https://cs.uwaterloo.ca/journals/JIS/VOL14/Klyve/klyve3.html) | [PrimeGrid](https://www.primegrid.com/forum_thread.php?id=10037) |
|---|---:|---:|
| Additional primes N | ≥1,525 | ≥1,606 |
| Distinct orders, any N | ≥96 | ≥118 |
| Distinct orders if N ≤ 1,650 | ≥97 | ≥123 |
| Orders used by at least two primes if N ≤ 1,650 | ≥15 | ≥15 |
| Additional primes if all their orders differ | ≥1,824 | ≥1,824 |

Each column assumes the corresponding reported search, through 6.7 × 10¹⁵ or 2⁶⁴. We did not repeat either search. The unrestricted distinct-order row uses no factor tables. A self-contained scan through 2²³ already gives **43 distinct orders**. The remaining rows use additional checked inputs. The 1,650 budget illustrates the tradeoff and imposes no ceiling on covers in general.

## Why counting periods together matters

A single period can look efficient if it reaches many positions left uncovered by the earlier periods. Several such estimates may require incompatible arrangements of those same positions. Bounding their combined reach raises the two lower bounds from 1,518 and 1,596 to **1,525 and 1,606** after an audit of 875 additional complete factorizations.

If the largest prime factor of the periods in an inclusion-minimal cover is 73, the corresponding bounds are **1,532 and 1,615**. That extra condition matters. The unrestricted calculation still leaves other largest factors possible.

[Argument and assumptions](Supply73.md) · [Certificate](groups.cert) · [Independent verifier](verify_groups.cpp) · [Results](verify_groups.txt)

## How the factor 73 rules out two boundary cases

First count pairs of uncovered positions. When one prime covers both positions, its square must divide a number fixed by their distance. This [distance argument](HoleWindows.md) leaves only one possible largest prime factor of the periods at the preliminary bounds of 1,384 and 1,438. That factor is 73.

Two of its multiples are especially restrictive. Among additional primes at least 2⁵², at most five can have order 2,044 and at most two can have order 2,190. [Lean proves both caps](statements/Order73.lean) without assuming primality of any large cofactor. Putting those caps back into the search eliminates both boundary cases and gives the intermediate bounds 1,385 and 1,439. The factor 73 argument applies to the eliminated cases. It does not require a cover at 1,385 or 1,439 to have that same factor.

[Two implementations and verification instructions](Verification.md) · [C++ output](tight_layers.txt) · [Python output](tight_check.txt)

**Why diversity is necessary.** Primes with one common order d must all fit, with their squares, inside 2ᵈ−1. After accounting for the first three primes, that size restriction bounds the fraction of still-open positions that all primes of order d can jointly reach. **Why repetition also matters.** The available small orders have limited capacity. Charging separately for each prime and each order used more than once gives a stronger restriction when the number of primes is limited.

[Derivation](OrderGroups.md) · [Three failed schedules](Backwards.md) · [Audit, assumptions and attribution](Verification.md) · [Exact rational output](exact.txt) · [Lean sources](OrdersLean.zip)

Research and verification with OpenAI Codex. [Apache 2.0](LICENSE).
