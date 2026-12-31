import TripleBendTiming
namespace TripleCount
open Real TripleEntropy AiryODE
noncomputable section

/-- The actual final charge goes directly to v. It can exceed the
interior charge when K*join v is just below the next integer.
The comparison for this one step only needs a bounded cost. -/
theorem lastPrice {v H D t : ℝ} {K n : ℕ}
    (hv : v ∈ Set.Ioo (1/log 3) 1) (eq : equation v = 0)
    (pk : 0 < K) (ph : 1 ≤ H) (pd : 0 ≤ D) (time : t ≤ H^3) (h : near v t K)
    (r : straightEnd K + n = bendIndex v K) (len : (n:ℝ) ≤ 2*H^3)
    {s b : ℕ → ℝ} (cell : ∀ i, straightEnd K ≤ i → i < bendIndex v K →
      ∀ x ∈ Set.Icc (node K i) (node K (i+1)),
        AiryODE.energy ((s i)^2) (b i) ≤
          (if i+1 = bendIndex v K then D else curvePrice v x + D/H)) :
    Bend.costSum s b (straightEnd K) n / H^2 ≤ airyCost v*H + (edgeLoss v D + D) := by
  let z := fun i => if i+1 = bendIndex v K then (0:ℝ) else b i
  have ez (i : ℕ) (e : i+1 = bendIndex v K) :
      AiryODE.energy ((s i)^2) (z i) = 0 := by
    simp [z,e,AiryODE.energy,root3,Real.zero_rpow]
  have pos : 0 < H := by linarith
  have low : Bend.costSum s z (straightEnd K) n / H^2 ≤ airyCost v*H + edgeLoss v D := by
    refine airySumPrice hv eq pk ph pd time h r len ?_
    intro i l u x m
    by_cases e : i+1 = bendIndex v K
    · rw [ez i e]
      exact add_nonneg (curveNN _ _) (div_nonneg pd pos.le)
    · simpa only [z,e,↓reduceIte] using cell i l u x m
  have upper : Bend.costSum s b (straightEnd K) n ≤ Bend.costSum s z (straightEnd K) n + D := by
    cases n with
    | zero => simpa [Bend.costSum] using pd
    | succ n =>
      have same : Bend.costSum s b (straightEnd K) n = Bend.costSum s z (straightEnd K) n := by
        apply Finset.sum_congr rfl
        intro k hk
        have k' := Finset.mem_range.mp hk
        have e : straightEnd K+k+1 ≠ bendIndex v K := by omega
        simp [z,e]
      have e : straightEnd K+n+1 = bendIndex v K := r
      have edge := cell (straightEnd K+n) (by omega) (by omega) _ (Set.left_mem_Icc.mpr
        (show node K (straightEnd K+n) ≤ node K (straightEnd K+n+1) from
          div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.le_succ _)) (by positivity)))
      simp only [e,↓reduceIte] at edge
      unfold Bend.costSum at *
      rw [Finset.sum_range_succ,Finset.sum_range_succ,same,ez _ e,add_zero]
      exact add_le_add le_rfl edge
  rw [← add_assoc]
  refine le_trans (div_le_div_of_nonneg_right upper (sq_nonneg _)) ?_
  rw [add_div]
  exact add_le_add low (div_le_self pd (one_le_pow₀ ph))
end
end TripleCount
#print axioms TripleCount.lastPrice
