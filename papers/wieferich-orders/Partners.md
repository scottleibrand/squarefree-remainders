# Testing the last layer of a cover

## The same selection has to work twice

Let r > 13 be the largest prime factor of a period in a minimal cover. Use the previous [layer recurrence](Verification.md) to bound the earlier hole density G from below by g. Include the 420 wheel, adding missing wheel rows if necessary. All earlier periods are coprime to r. There are h additional rows at r and at most one ordinary row. Write R = r−1.

Each additional row has period ru. Let W(u) bound r times its density of hits on earlier holes, using the wheel profile. Since the ordinary row can cover at most one r-residue, the selected rows satisfy

    sum W(u) ≥ R g.

Now focus on a proposed row of period rt with r coprime to t. Take all earlier holes in its chosen class modulo t. If their density is x, the row hits exactly x/r by CRT. The ordinary row covers at most x/r of this same set. A partner of period ru meets the class on at most 1/lcm(t,ru) of all positions. This is 1/(r lcm(t,u)), even if u contains r. Counting the target row itself among the partners gives

    sum 1/lcm(t,u) ≥ R x.

Both inequalities use exactly the same h choices. For a = 0, 1, 2, 4, take the h largest credits

    4/lcm(t,u) + a W(u)

over the full menu, with multiplicities. Subtract a R g from their sum and divide by 4R. This bounds x whenever the target is used. A negative result forbids the target, so zero credit is safe. Cap its original W(t) by the smallest bound. For unknown ru > 10000, use W ≤ r/10001 and lcm(t,u) ≥ t (floor(10000/(rt))+1). Keep the original bounds for untested targets. Finally require that the h largest revised credits still sum to at least R g. All credits are rounded upward at scale 10^12. This procedure avoids enumerating joint choices of phases.

## The remaining singleton cases

At least 2R−h paid rows must be alone in their r-residue. Use the [common modulus](HoleWindows.md) M of singleton projected periods, including any ordinary singleton. All earlier holes lie in one class modulo M. Therefore g M is at most the maximum wheel survival fraction on such a class. If h = R then the ordinary row is necessary and its projected period divides M.

A paid singleton has period rt with t dividing M, r coprime to t and rt > 1228. At most floor(((r−1)φ(t)+2)/(2b)) such primes can share it. Indeed their squares divide Φ_rt(2), which is less than 2^(φ(rt)+2). To see the latter estimate, use the Möbius product and bound the denominator corrections below by the product of (1−2^−j) over all positive j. The first two factors give 3/8 and the rest have product at least 1−sum_{j≥3} 2^−j = 3/4. Summing the caps over divisors gives the test. For efficiency we skip it when 1/g exceeds 500.

[Formal inequalities](statements/Partners.lean) · [Weighted application](JointCoordinates.md)
