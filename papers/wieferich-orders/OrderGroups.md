# A finite cover needs both diversity and repetition

A row is one active odd prime square. It blocks a congruence class of exponents, with period the order of two modulo that square. Count only **additional** base-two Wieferich primes, excluding 1093 and 3511. Write N for their number and Mₖ for the number of different exact orders used by more than k of them. Thus M₀ counts distinct orders and M₁ counts orders shared by at least two different primes. These are necessary conditions for a fixed finite cover of all exponents. They apply without any restriction on the largest order.

| Prime search input | M₀ with no bound on N | M₀ if N ≤ 1500 | M₁ if N ≤ 1500 | M₂ at the lower endpoint |
|---|---:|---:|---:|---:|
| [Dorais–Klyve](https://cs.uwaterloo.ca/journals/JIS/VOL14/Klyve/klyve3.html) | 96 | 107 | 34 | 13 |
| [PrimeGrid report](https://www.primegrid.com/forum_thread.php?id=10037) | 118 | 135 | 44 | 0 |

The last column uses the [lower endpoints](HoleWindows.md) of 1,385 and 1,439 respectively. M₂ counts orders occurring at least three times. A zero in this column means that this inequality supplies no positive bound. At these endpoints the same calculation requires at least 114 and 140 distinct orders, of which at least 53 and 56 respectively occur at least twice. These are separate constraints on the same hypothetical cover.

The unrestricted column needs no Cunningham or Cassidy inputs. Our [local scan](Verification.md) alone gives 43 there. The remaining columns also assume the [capacity and Cunningham checks](Verification.md) and [1666 exclusion](Backwards.md). Even with N ≤ 1800, at least two orders must repeat under either set of inputs. With no repeats N must reach 1824. We did not repeat either external prime search. No claim that any of these arrangements exists.

## A whole order costs at least 2b bits per prime

Take b = 23, 52, or 64 so every additional prime is ≥ 2^b. Grant the primes 3, 5 and 7 for free, choosing arbitrary phases if absent. Their periods are 6, 20 and 21. Translate the first phase to zero. Among the 420 positions let R survive, and let A(g) be g times the maximum number of survivors in one class modulo g, for g dividing 420. Then A(1)=R. A row of period d can hit at most A(g)/(420d) of all exponents by CRT, with g=gcd(d,420).

Let c additional primes share this order. Their squared product divides 2^d−1, so 2bc ≤ d. If g>1 take its smallest prime factor q and t=d/q. Each of these primes already has order d modulo the prime itself. Their squared product therefore divides (2^d−1)/(2^t−1), which is strictly below 2^(d−t+1). Integrality gives 2bc ≤ d−t. Across all 20 × 21 choices of phases, A(g)(q−1) ≤ Rq for every g>1. Consequently in **all** cases

    c A(g)/(420 d) ≤ R/(420 × 2b).

Even an order with arbitrarily many suppliers buys at most 1/(2b) of the initial holes. The [four profiles](order_groups.txt) grant all other primes through 4096 at their actual periods. For ordinary primes above 4096 use the [tail bound](statements/SetbackMass.lean) 1/192 + 4/945 on the fraction of all positions. At least 0.917535 of the initial holes remain for additional primes. Round 2b times the exact remaining proportion up to an integer.

## Paying for a second or third prime on the same order

For fixed z,y ≥ 0 charge z per prime and y per order used more than k times. The checker proves inequalities of the form zN + yMₖ ≥ h. For example the PrimeGrid row with z=325/10⁶ and y=1600/10⁶ gives h=0.557000323504. At N=1500 this requires M₁ ≥ 44. Every such order d requires at least two distinct squared prime factors of the same primitive part Φ_d(2).

Start h at R/420. Maintain that the actual gap G plus fees F already paid is at least h. Process orders through 5000 by increasing largest prime factor r, putting factors ≤7 together in a preliminary group with r=1. Include the ordinary primes 11 through 4096 at their own prime, and both known Wieferich primes at 13. All earlier periods are coprime to the current r when r>1. No row in this group can remove more than G/r or its individual bound w=A(g)/(420d).

When G exceeds h, replacing it by h in this last cap needs justification. Use the [layer lemma](statements/LayerSurvival.lean) at the lower gap max(0,h−F). It allows subtracting the sum of the clipped row bounds from that lower gap. Indeed if at least r rows are clipped the conclusion is trivial. Otherwise the expression using only those clipped rows increases with the starting gap, and each remaining row can be charged at w. Now enlarge the subtracted terms to min(h/r,w). For r=1 ordinary subtraction clipped at the whole gap suffices.

For known rows subtract this amount. For an additional order of capacity c let v=max(0,min(h/r,w)−z). Subtract only

    max(min(k,c) v, c v − y).

These alternatives bound the net loss when the order uses at most k primes or more than k primes. Update h once per group. Finally subtract the ordinary tail above. Orders past 5000 can each remove at most 1/5001 per prime and are entirely paid for by z. A cover has zero final gap. This proves the stated fee inequality including the long orders. The code rounds the lower gap down, all charges against the gap up and checks at two integer precisions.

[Lean](statements/OrderGroups.lean) checks the quotient bound given the factorization, the wheel inequality from its finite test, the fee maximum and transfer algebra. [Axioms](OrderGroups.txt). The grouping, enumeration, tables and numerical conclusions are external.

[Replay and dependencies](Verification.md) · [Schedule exclusions](Backwards.md)
