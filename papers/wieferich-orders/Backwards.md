# Which schedules can prime squares actually supply?

[Follow-up for unrestricted periods and repeated orders](OrderGroups.md)
The three schedules below partition the positive exponents into residue classes. Each line i,t,j,q in one of their CSVs denotes q addresses i+17(j+tk) for 0 ≤ k < q, with period 17tq. We now have obstructions to assigning one prime square to each address. They allow reuse wherever the phases permit it.

| Schedule | Requested | Obstruction |
|---|---|---|
| [3,173 rows](cooperation23.csv) | 14 classes modulo 1,666 | No prime square supplies even one |
| [7,863 rows](cooperation64.csv) | 4 classes modulo 1,666 | Same |
| [13,352 rows](cooperation_long.csv) | 42 classes modulo 7,225 | At most 41 suppliers, assuming [PrimeGrid's reported search](https://www.primegrid.com/forum_thread.php?id=10037) |

The first two use checked factorizations and no assumption on Wieferich searches. The last uses the external search through 2^64, which we did not repeat. We have not ruled out dividing a leaf among several longer progressions. We give a separate test for unrestricted rearrangements inside each family below.

## What the period demands

A fixed odd prime p can supply the entire progression a mod d exactly when the order of 2 modulo p² divides d and the chosen input agrees with 2^a modulo p². In particular p² divides 2^d−1. Conversely distinct suppliers can be assigned their phases by CRT. A shared prime requires all its assigned phases to agree modulo its actual order. This explains why counting distinct primes per requested row can be too strong when smaller periods are available.

A check with [Cunningham's base-two data](https://homes.cerias.purdue.edu/~ssw/cun/) gives 21 distinct primes whose product equals 2^1666−1. This rules out even the shorter periods. [Factors and requested addresses](reverse_schedule.txt). We reconstruct the product, test all stated primes using FLINT and run APRCL separately above 64 bits.

## Two branches compete for the same number

The long schedule uses 25 leaves from (0,17,3,25) and 17 more from (5,25,2,17). They have 42 distinct addresses at the same period 7,225 = 5² × 17². A shorter order would divide 1,445 or 425. The factors in those two smaller numbers, counted once in their union, form a list of 16 distinct primes. Add 6,936,001. Their product times

    N = (2^7225 − 1)(2^85 − 1) / [(2^1445 − 1)(2^425 − 1) × 6936001]

equals 2^7225−1, and N is coprime to the product of the 17 removed primes. In particular **every** available prime square is in N. The check verifies gcd(N,2^1445−1)=gcd(N,2^425−1)=1. Thus any p with p² dividing N has exact order 7,225 already modulo p. Its order modulo p² must also be 7,225. By Fermat this makes p Wieferich and p ≡ 1 modulo 14,450. Neither 1093 nor 3511 can qualify. With no shorter supplier one prime can hit only one of these addresses.

If 42 distinct primes qualified, their product P would satisfy N = P²h. Since N ≡ 1 modulo 14,450, so does h. The prime-search input implies

    1 ≤ h ≤ floor(N / 2^(128 × 42)) = 2,659,564,794,426.

There are 184,052,927 candidates. For each of them N h would have to be a square. Two computations exclude every candidate. The [Python check](reverse_schedule.py) reuses the [periodic bit masks](cassidy/capacities.py) from our independent check of the Cassidy project’s kernel screen, with odd primes through 199 and exact division for any survivor. The [C++ check](quotient.cpp) tests each h directly using the disjoint set of 49 primes between 201 and 499. **Zero** candidates even pass those residue tests. This second calculation shares the computed N and upper endpoint, which the first checks exactly. [Log](quotient.txt).

Equivalently, without using PrimeGrid, realizing these two branches would force an additional Wieferich prime below 2^64. This is a test of the arithmetic of an entire family of rows with no choice of phase left to search.

## How much freedom does rearrangement buy?

Forget the tree, its phases, and its multiplicities. For each schedule let D be the **union of the divisors** of all requested periods. Now allow any finite covering whose actual orders belong to D, even if no original leaf is supplied directly. D need not contain every divisor of the lcm. Restricting larger refinements or cross-products is essential.

| Allowed family | Size of D | Published cutoff A | PrimeGrid cutoff B |
|---|---:|---|---|
| Small | 379 | Coverage ≤ 82.1913% | Coverage ≤ 72.0040% |
| Middle | 809 | ≥ 2,625 additional primes, ≥ 96 different additional orders | ≥ 3,033 primes, ≥ 125 orders |
| Long | 1,006 | ≥ 2,516 additional primes, ≥ 87 different additional orders | ≥ 2,940 primes, ≥ 110 orders |

A uses 2^52, below [Dorais–Klyve's published cutoff](https://cs.uwaterloo.ca/journals/JIS/VOL14/Klyve/klyve3.html). B uses 2^64. Both use our [earlier order and Cunningham audit](Verification.md), including the 305 extra rows, plus the new 1666 exclusion. Only B uses the 7225 exclusion. In each column we grant all allowable ordinary primes and both known Wieferich primes for free. Counts refer to additional primes needed for any full cover under that restriction. No assertion of attainability.

The middle family in B would require **at least 45 different orders each with at least eight distinct additional Wieferich primes**, at least 11 orders each with at least twelve, and at least one with thirteen. The long family would need at least 34 orders with eight each and one with twelve. Each such order d requires the corresponding distinct prime squares in the same primitive factor Φ_d(2). These are simultaneous demands on its arithmetic. A prime count without information about how the primes cluster by order would miss this constraint.

### Proof of the bounds

Every ordinary prime p contributes a period divisible by p. Since D is divisor closed it suffices to enumerate primes p in D and check orders modulo p², adding the known exceptions separately. Deduct their full reciprocal periods from one to get G. For additional primes of period d let c_d be the [primitive bit bound](Verification.md) after the stated exclusions and n_d the actual number used. A covering requires

    G ≤ Σ n_d/d,    0 ≤ n_d ≤ c_d.

The largest possible sum at a fixed prime count fills slots by increasing d. To force many orders with at least k primes, grant every order min(k−1,c_d) primes free of charge. The remaining deficit must be met by orders with n_d ≥ k. Sort their potential extra credits max(c_d−k+1,0)/d in decreasing order. Even the largest possible credits must pay that deficit. This includes the distinct-order bound at k=1. The peak is the smallest k for which Σ min(k,c_d)/d reaches G. [Exact rational program](family_limits.py) · [results](family_limits.txt). These are necessary conditions, with all phase conflicts ignored.

## Reproduce

See [verification instructions](Verification.md), [Lean implications](statements/ReverseSchedule.lean) and [axiom reports](ReverseSchedule.txt). The order restrictions apply to these designs. Subdivision into longer progressions remains possible.
