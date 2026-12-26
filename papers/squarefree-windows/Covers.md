# Minimum numbers of distinct prime squares for 60–66 consecutive failures

How many primes does it take to explain why subtracting each of the first k positive powers of two fails to leave a squarefree number?

Choose an odd n > 2ᵏ and a set S of odd primes. For every j from 1 through k, require some p in S with p² dividing n − 2ʲ. Minimize the size of S over both n and S. The [A377587 question](README.md) instead minimizes n.

| k | 60 | 61 | 62 | 63 | 64 | 65 | 66 |
|---|---:|---:|---:|---:|---:|---:|---:|
| Minimum distinct primes | 47 | 47 | 47 | 48 | 49 | 49 | 50 |

A cover of 62 positions with 47 primes has a further restriction. **n must be 29 or 202 modulo 225.** This is a necessary condition. See [Rigidity.lean](lean/Rigidity.lean).

## Why the minimum rises at 64

If the same square covers two positions a distance d apart, it divides 2ᵈ − 1, since the prime is odd. The [finite certificates](lean/Gaps.lean) for distances 1 through 65 leave only 9, 25 and 49 as possible repeaters. Their periods are 6, 20 and 21.

A prime of period t can save at most ⌊(k − 1)/t⌋ primes compared with using a separate prime at every position. Subtracting the three allowances from k gives a lower bound. At 61 we can also restrict any cover to its first 60 positions, which already require 47 primes.

At 64 the allowances suggest that 48 primes might suffice. That would require all three squares to reach their maximum hit counts of 11, 4 and 4 without overlap. The only four positions spaced 21 apart are 1, 22, 43 and 64. Their residues modulo 20 are 1, 2, 3 and 4. Every four-hit progression of step 20 must begin at one of those residues. So the squares 25 and 49 must share a position, and at least 49 primes are needed. [Capacity.lean](lean/Capacity.lean) checks the joint bound.

At 65 a four-hit progression for 25 can start at 5. Take positions 5, 25, 45, 65 for 25 and keep 1, 22, 43, 64 for 49. For 9 take 2, 8, …, 62. These 19 positions are disjoint, leaving 46 singletons. The total is 3 + 46 = 49.

## Attaining the bounds

Each selected progression fixes one congruence for n modulo its prime square. Assign a fresh prime to each remaining position. The Chinese remainder theorem combines these conditions with odd parity, and adding a multiple of the combined modulus gives n > 2ᵏ.

[check.py](check.py) enumerates the joint choices for 9, 25 and 49. [Witnesses.lean](lean/Witnesses.lean) checks concrete examples for every length. [Results.lean](lean/Results.lean) combines the two inequalities in SquareCost.table and states the residue restriction in SquareCost.phases.

[Replay instructions and license](README.md#replay-both-notes) · [Verification log](replay.txt)
