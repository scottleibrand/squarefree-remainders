import TripleReverseCosts
namespace TripleCount
open Real Finset TripleEntropy
noncomputable section

def overlapTerm (K i : ℕ) (u : ℝ) := capped i K * exp (-u)

variable {p η H W u : ℝ} {K r n m : ℕ}

/-- The forward envelope is imposed *before* each free step. This also
covers the last arrival, without a second test at the endpoint. -/
theorem forwardCost (h : r+(m+1)=n) (p0 : 0 < p) (p1 : p < 1)
    (e : 0 < η) (q : 0 < H) (rounded : (K:ℝ) ≤ r*p+1) (h0 : 0 ≤ TripleEntropy.penalty p)
    (room : η*n ≤ H^3*((1-TripleEntropy.penalty p)*log (3/2)))
    (small : η*n ≤ H^3/2) (s : TripleEntropy.slope (TripleEntropy.penalty p) = u)
    (x : Times r) (y : Times (m+1)) (pos : ∀ i, 0 ≤ y i)
    (high : tangent p r K + H - W ≤ totalGap x)
    (above : ∀ i ≤ m, curve u (p*η/2) H i ≤ partialTime y i) :
    clockSum (join h x y) (overlapTerm K) ≤ clockSum x (overlapTerm K) +
      ((m+1:ℕ):ℝ)*exp (W+u+1-H/2) := by
  rw [splitClock]
  apply add_le_add_right
  have z : ∑ _i ∈ range (m+1), exp (W+u+1-H/2) = ((m+1:ℕ):ℝ)*exp (W+u+1-H/2) := by
    simp
  refine le_trans ?_ z.le
  refine sum_le_sum fun i hi => ?_
  have im : i ≤ m := Nat.le_of_lt_succ (mem_range.mp hi)
  have cmp := mul_le_mul_of_nonneg_left
    (show ((r+(i+1):ℕ):ℝ) ≤ n by exact_mod_cast (show r+(i+1) ≤ n by omega)) e.le
  have t := TripleEntropy.parabola p0 p1 e (pow_pos q 3) rounded h0 (cmp.trans room) (cmp.trans small)
  refine (mul_le_mul_of_nonneg_right t (exp_pos (-(totalGap x+partialTime y (i+1)))).le).trans ?_
  rw [←exp_add,exp_le_exp]
  have a := (above i im).trans (nondecreasing pos (Nat.le_succ i))
  unfold curve at a
  have mono : (p*η/2)*(i:ℝ)^2/H^3 ≤ (p*η/2)*((i+1:ℕ):ℝ)^2/H^3 := by
    gcongr
    exact Nat.le_succ i
  unfold tangent at high ⊢
  rw [s] at high ⊢
  push_cast at mono ⊢
  linarith only [mono,high,a]

end
end TripleCount
#print axioms TripleCount.forwardCost
