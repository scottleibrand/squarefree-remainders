# Methods and coverage argument

Write E for the active exponents. Use 1 through 14 for odd integers, and 0,1,2,3,5,6,7,8,9,11 in the class 7 modulo 36. Above 2048 the missing exponents 4 and 10 always fail in the class because 9 divides the remainder. For exponent 0 in this class the remainder is 2 modulo 4. Each possible active obstruction is an odd prime square.

If one prime q witnesses two failures at a < b then q² divides 2^(b−a) − 1. In the gaps used here only 3 can repeat, and repeats have gap at least six. This uses the short-window separation of [Harman and Paquin](https://arxiv.org/abs/2610.07214), Lemma 4. See Coverage.lean for the shorter finite check, cancellation argument and omitted-prime bound.

## Large witnesses

With two active slots having witnesses above Z, search for pairs. In the odd case write n = 2x+1. Each large square dividing 2m+1 gives an index m. A pair of relevant indices differs by 2^i − 2^j for 0 ≤ j < i ≤ 13. The number of trailing zeros gives j, hence i and x. The code uses equal and adjacent cells of width 8192, checks exact distances and keeps the last 8192 positions at every chunk boundary. The centre belongs to exactly one output chunk. For other slots test membership in the event list or divisibility by a smaller square.

For the class n = 36x+7 each exponent and prime above Z give one residue for x modulo the square. Index equalities in hash buckets are checked exactly. Events at different exponents with equal x trigger a check of all remaining remainders. For large primes both searches enumerate the cofactor d in n − 2^e = d q² and determine the exact allowed prime range. The class allows even d for exponent zero.

## Small witnesses

If a complete failure is missed by the pair criterion, at most one slot lacks a witness through Z. The small-witness search enumerates all centres satisfying that last condition, even those with a successful exponent. Choose one small witness per available slot, preferring 3. Discard witnesses equal to 3. At least 10 distinct primes remain in the odd search and 9 in the prime class. Let r denote the corresponding number. Take the r largest, ordered p₁ > ⋯ > pᵣ. This choice ensures that any extra chosen primes above 3 fall below every assigned prime.

| Case | Condition | Assigned | Smaller primes required |
|---|---|---|---|
| A | p₂ > X | p₁,p₂ | r − 2 |
| B | p₂ ≤ X and p₄ > Y | p₂,p₃,p₄ | r − 4 |
| C | p₂ ≤ X and p₄ ≤ Y | p₂,p₃,p₄,p₅ | r − 5 |

Use (Z,X,Y) equal to (40000,450,65) and (22000,350,55) respectively. Every injection into active slots gives one progression a+Mj by the Chinese remainder theorem. Count marks for each unassigned exponent and prime smaller than the last assigned prime. A collision at the same slot can inflate the count. Omitting 5 and 7 lowers the required count by two. The initial byte is 128 minus this reduced threshold. It gains at most 12 × 9 because 11^20 exceeds 2^62 and there are at most 12 remaining slots. Overflow is impossible on the specified inputs.

After removing hits at 3, check remaining slots directly. At most one slot in A can lack a smaller prime, or two in B and C because p₁ was omitted. In the latter case one of two gaps must be covered by a larger prime through Z. The final check prints all small witnesses and at most one missing slot. Factor that remainder or supply a proper divisor for a composite centre. The separate census uses ascending assignments and successive lifting of residues. Agreement of the counts and first moments modulo 2^64 cannot catch every possible filtering error.

## Restricted constructions

Force exponent zero with 2 and select shifts for 3 and optionally 5 and 7. For a complementary split of the remaining shifts, let the residues be a modulo L and b modulo R. The candidate is a + Ld where d is the least nonnegative residue of (b−a)/L modulo R. The cyclic predecessor of b/L among the a/L residues minimizes d. Break ties by smaller a. A bucket index accelerates this step. With 16 free slots split eight and eight, 1,037,836,800 partial assignments cover 20,922,789,888,000 permutations. The separate focused search fixes eight further small prime squares, requires all but two of the remaining slots to have witnesses through 89 and checks through 4000. All restrictions concern discovery only.
