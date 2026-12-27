# Can the required periods actually occur?

This intermediate result predates the [weighted thresholds](JointCoordinates.md). Under PrimeGrid the earlier 1,650 budget is now excluded.

**Research note for Erdős #11.** The five cases left at the old bounds all fail. Each needed at least three different Wieferich primes with period 1,752. That period cannot occur for even one. Counting how several periods compete for the same holes gives a further improvement.

Count distinct base-two Wieferich primes besides 1093 and 3511 in a finite system of prime squares spoiling **every** positive exponent. Take an inclusion-minimal subcover before specifying the largest prime factor r of its periods. The unrestricted lower bounds then apply to every finite cover. A and B are alternatives.

| Assumed external search | [Previous](HoleWindows.md) | Extended order audit | With joint tests | If r = 73 |
|---|---:|---:|---:|---:|
| A · [Dorais–Klyve](https://cs.uwaterloo.ca/journals/JIS/VOL14/Klyve/klyve3.html), through 6.7 × 10^15 | 1,384 | 1,518 | **1,525** | **1,532** |
| B · [PrimeGrid report](https://www.primegrid.com/forum_thread.php?id=10037), through 2^64 | 1,438 | 1,596 | **1,606** | **1,615** |

The cutoffs refer to prime values. Neither search was rerun. We use b = 52 or 64 as a conservative bit threshold and the respective [Cassidy capacities](Verification.md) with their own search premises. We also use the [Cunningham data audit](Verification.md#arithmetic-behind-the-bounds) with its extension below. The numerical results combine Lean lemmas, mathematical deductions and external computer checks. No examples attaining any of these bounds are known here. A single odd integer with only finitely many eligible subtractions need not have a cover of this kind.

## Why 73 failed at the old boundary

The old calculation forced r = 73 at equality. This says 73 divides a period. The prime supplying that period can be much larger. Repeated periods mean distinct primes give the same cycle length. Each can choose a different phase, but all their squares must divide the same integer.

For each surviving case, [reprice the slots](forced73.py) after reducing the available count of period 1,752. Always refill from the best remaining choices. The [trace](forced73.txt) gives these necessary counts.

| Case | Additional primes with periods divisible by 73 | Minimum of period 1,752 |
|---|---|---|
| A | 208, 209, 210 respectively | 3, 4, 4 |
| B | 233, 234 respectively | 3, 3 |

A Wieferich prime with period d has order d already modulo p. Thus its square divides the primitive part Φ_d(2) of 2^d−1, since p divides no earlier part. At d = 24 × 73 this is

    Φ_1752(2) = (2^584 − 2^292 + 1) / 241.

The audited Cunningham row gives four distinct prime factors of this integer, each occurring once. This rules out the required squares. There is a second obstruction even granting every slot at 1,752. For primes ≥ 2^52, [Order73](statements/Order73.lean) proves that at most five can have period 2,044 and at most two can have period 2,190. This argument uses checked integer identities and coprimality, without assuming large listed factors are prime. Applying these two caps jointly leaves a strictly positive shortage in all five cases (last column of the trace).

The [extended audit](supply_audit.py) checks 875 complete entries from 1,651 through 6,000 in the same pinned data. These include nine multiples of 73, listed in the [log](supply_audit.txt). We check products and distinctness within each entry, using FLINT and APRCL above 64 bits. Incomplete rows remain possible. The [C++](supply_layers.txt) and [Python](supply_check.txt) calculations then give the middle bounds.

## A constraint that works even when the factors are unknown

Suppose the earlier periods leave a fraction G of positions open. The same set of open positions is copied into all r residue classes. A row can appear efficient on its own yet demand a different shape of that set from the one other rows need.

For a group of last rows with periods r t_i and r coprime to each t_i, take D a common multiple of the earlier periods and these t_i, still coprime to r. Write H for the open positions modulo D. Scale gains by r. A row hits at most one lift of each position in H among the r lifts modulo rD. Its projected hits P_i occupy one class modulo t_i. Thus its scaled gain is at most |P_i|/D. The intersection of two projections has size at most D/lcm(t_i,t_j). Counting the first hit at each position once, and each repeat against a pair, gives

    sum of scaled gains ≤ G + sum over i < j of 1/lcm(t_i,t_j).

The rows may serve different residues modulo r. Their projections still compete for the same H. Other rows, including those with periods divisible by r², retain their individual upper bounds. Passing to a larger common period preserves the normalized counts.

Use the [earlier profiles and slot capacities](Verification.md#recurrence-for-the-last-prime-factor) and [gap recurrence](HoleWindows.md). For h additional rows at r, sort scaled individual credits W_i before clipping to the gap. Include long-period placeholders at the rounded-up 1/10001 rate before scaling by r. Let z be credit h+1. Among the first h choose disjoint groups T. Each group's guaranteed loss at a lower gap g ≤ G is the smaller of

* min over T of (W_i − z), since an unused slot can only be replaced from beyond the first h, and
* sum over T of W_i minus g minus the pair sum, if all those slots are used.

Pair unmatched top slots injectively with outside replacements, padding with zero if necessary. This justifies adding losses across disjoint groups. Use only positive losses. Each can decrease by at most G−g at the actual gap. In the branches tested there is at most one free ordinary row, credited up to g, so at most r−1 groups suffice to keep the total increase in credits within r(G−g), the increase in required coverage. This is why a lower bound on the earlier gap is enough. All comparisons use integer arithmetic at scale 10^12 with upper rounding on credits and pair costs, lower rounding on gaps.

One remaining B case with r = 113 has 112 additional rows and one ordinary row. Every residue needs a singleton. The [common projected modulus](HoleWindows.md#one-supplier-per-residue) M including the ordinary row is at least 128 by the quotient bound on the 112 paid rows. The gap gives M ≤ 130. The ordinary period is 3,164, so 28 divides M, impossible.

[ProjectedRows](statements/ProjectedRows.lean) proves the lift injection, projection constraint, joint count, discount and gap inequalities, and the last numerical contradiction including the ordinary period. The [Python search](grouped.py) chooses groups. A [separate verifier](verify_groups.cpp) recomputes the gap recurrence and checks the [certificate](groups.cert) with the other menu generator. It [accepted](verify_groups.txt) 392 branches and 9,326 group charges. Both calculations share the underlying data and mathematical reduction. The first unrestricted cases left by the [search](grouped.txt) have r in {79, 83} for A or {83, 113} for B. Passing a test only means it was inconclusive.

## What a surviving 73 case would require

At **exactly 1,532 additional primes in A or 1,615 in B, with r = 73**, each row of this table is necessary. For each entry k the verifier caps that period at k−1, restores all other allowances and rules out every remaining branch. These are simultaneous lower bounds. Larger budgets can evade them.

| Period | A | B |
|---:|---:|---:|
| 1,387 | 11 | 9 |
| 1,533 | 5 | 5 |
| 1,679 | 10 | 9 |
| 1,825 | 8 | 9 |
| 1,971 | 9 | 8 |
| 2,117 | 13 | 11 |
| 2,263 | 15 | 12 |
| 2,409 | 8 | 9 |
| 2,555 | 11 | 9 |
| 2,701 | — | 5 |

For example, the **same 390-digit integer**

    T = (2^1387 − 1) / ((2^19 − 1)(2^73 − 1))

must be divisible by the squares of at least 11 or 9 distinct primes respectively, all 1 modulo 2,774. The pinned Cunningham table marks this entry C390. The audit establishes no such primes for it.

After dividing T by the product of any such set of squares, the remaining integer is 1 modulo 2,774 and 7 modulo 8. Hence it is 2,775 modulo 11,096. None of the first 95 positive possibilities divides T, so the remainder is at least 2^20. This implies the following simultaneous bounds within the period-1,387 group.

| Case | One prime below | A second, different prime below |
|---|---:|---:|
| A | 2^58 | 2^59 |
| B | 2^71 | 2^72 |

For example, if B has at most one prime below 2^72, then T ≥ 2^(128 + 8 × 144 + 20) = 2^1300, impossible. [Forced1387](statements/Forced1387.lean) checks divisibility, the remainder screen and both two-prime implications. The count premises come from the external verifier. The [Lean reports](Forced1387.txt) use standard axioms only.

A useful follow-up would be any independently established exclusion of even one of the required period families. For the unrestricted bound the more relevant question is which orders the 79, 83 and 113 cases must simultaneously realize. There is no reason yet to expect this method alone to exclude every possible largest factor.

## Replay

Follow [the verification instructions](Verification.md). The numerical replay regenerates the capacity files, checks the additional factors, reconstructs the groups and compares the certificate byte for byte. A separate C++ implementation verifies it using the labelled menus from [supply_menu.py](supply_menu.py).

Each certificate record starts with b, profile, mode, r, h, scaled gap and number of group descriptions. Modes 0 and 1 exclude the budget just below the global and 73-specific bounds respectively. Mode 2 excludes a branch at the 73-specific endpoint. Larger modes give t for a cap on period 73t there. Each group description gives multiplicity, length and the list of projected periods.

Run `bash replay.sh --lean` after the Mathlib setup to check the formal components. The external prime searches, numerical loops and the application of the lemmas to the certificate remain separate.
[Order73 report](Order73.txt) · [ProjectedRows report](ProjectedRows.txt) · [Forced1387 report](Forced1387.txt)
