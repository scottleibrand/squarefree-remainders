# Where a cover has to spend its remaining classes

## Case 427 has an exact tradeoff

In the [normalization and notation of the grid replay](README.md), G counts all gaps modulo 55,440. H counts gaps in the class of the 18-row modulo 6. The old slope 16 can be replaced by **9**, and no smaller real number works in that bound. The minimum of λG + H over all grid layouts extending 427 is

| Range | Exact minimum | One attaining pair (G,H) |
|---|---:|---:|
| 8 ≤ λ ≤ 9 | 7806λ + 2533 | (7806,2533) |
| 9 ≤ λ | 7804λ + 2551 | (7804,2551) |

The two lower certificates are [9G+H ≥ 72787](slope9.txt) and [8G+H ≥ 64981](slope8.txt). Interpolate linearly between 8 and 9, then add (λ−9) times G ≥ 7804 beyond 9. [Direct enumeration](frontier.py) checks three complete layouts, including (7807,2525) attaining the bound at 8. Allowing just two more total gaps can remove 18 gaps from the expensive class. This explains the failure with slope 8 anchored at (7804,2551). We have no description below 8.

For an outside class use the [same mean on a projected residue](README.md#consequence-for-outside-moduli) with weights λ and λ+1. Its contribution is at most λ/m unless 18 divides its modulus m. Thus for all outside moduli T together, writing B for their reciprocal sum and C for the part with 18 dividing m, every extension requires

    9B + C ≥ 72787/55440     and     8B + C ≥ 64981/55440.

These calculations do not use Pérez's estimates.

## The seven weighted tests

We ran the [integer checker](https://github.com/scottleibrand/squarefree-remainders/tree/b58ad1ca7b5ec58da7e5e8bbb84811ea4ceca3a4/papers/erdos-273) starting from its committed fees.txt. [Replay output](weighted-replay.txt). All seven tests closed. At **371** the same price vector also proves at least **9429** gaps, up from 9421 in the earlier computation and 9349 in the unconstrained finite problem. The minimum attainable by a full cover remains unknown. This is per 55,440 and is conditional on the comparison estimates and the conversion to fees detailed in [the source note](https://github.com/scottleibrand/squarefree-remainders/blob/b58ad1ca7b5ec58da7e5e8bbb84811ea4ceca3a4/papers/erdos-273/weighted.md). This replay did not independently regenerate the price table, verify Pérez's estimates or redo the separate 375 exclusion. A gap lower bound still leaves layouts with larger gap counts.

## What remains after every 11-smooth modulus?

Call a modulus smooth here if its prime divisors all belong to 2,3,5,7,11. Consider any finite collection of admissible shifted primes m=p−1 ≥ 4, at most one class each. What density remains after all its smooth classes? This matters because each remaining point must use some modulus with a factor at least 13. No assumption that the 19 starts exhaust all covers is needed for these individual tests.

The earlier [escape.py](../escape.py) prices all outside smooth moduli using the points that survive the first six classes. We can afford to keep **all 13 classes dividing 720** and recalculate both costs together. Results in [smooth.txt](smooth.txt) give, per row, start, local gap floor, surviving trillionths, weighted floor, weighted surviving trillionths. The last pair repeats the first unless a conditional improvement is available. The unrestricted bound improved over the earlier six-class calculation in every row. For 371 it moves from 54,378 to 56,793 parts per million, or from 55,676 to 58,188 with the respective weighted bounds. Both comparisons round down. No additional configuration is eliminated.

For a prefix of grid classes of moduli dividing 720 let A be the surviving addresses modulo 720. Write h(d) for the maximum number of A in one d-class. Grant any missing grid moduli arbitrary addresses. Ignoring overlap, each remaining grid modulus m can hit at most (77/t)h(m/t) points where t=gcd(m,77). This follows from the independent 7- and 11-coordinates above each such address. Therefore use as a lower bound the larger of the certified floor and

    77|A| − sum of (77/t)h(m/t) over remaining grid moduli.

Divide by 55,440. Subtract the upper price of all smooth m outside the grid. Each costs at most d h(d)/(720m) where d=gcd(m,720), by CRT. Both estimates hold on the same branch. The price cannot increase as A shrinks. A prefix bound already above the best final bound can be skipped. All missing classes can be added since doing so only removes gaps. In a complete covering the supplied weighted bound applies after completion as in the source note.

[smooth.py](smooth.py) enumerates every even smooth m through 10^11. It rejects only moduli dividing the grid or failing a necessary primality test for m+1. For the unexamined tail charge the entire remaining even smooth reciprocal sum, starting at the Euler product over 3,5,7,11 since the positive powers of two have reciprocal sum one. All prices round up. [smooth.cpp](smooth.cpp) uses the parity-relative orbit test in [fibers.cpp](fibers.cpp). This preserves h(d) since all d used are even and these permutations map congruence classes onto congruence classes. Swapping the order of 30 and 36 reproduces the table.

[Lean](Grid.lean) checks interpolation, slope necessity, and the prefix comparison and monotonicity steps. The orbit search, arithmetic tables and numerical premises remain external. [Axiom output](Grid.txt).

[Verification commands](../Verification.md) · [Original finite calculation](../README.md)
