import BendDegree
namespace TripleBend
open Real Filter TripleCount TripleEntropy AiryODE
noncomputable section
variable {v : ℝ}

/-- Keep the quadratic entrance cost of the direct stochastic theorem. -/
theorem quadratic (h : RootRate v) :
    ∃ D : ℝ, 0 < D ∧ ∀ (K : ℕ) (A s : ℝ), 1 ≤ A → 0 ≤ s → s ≤ 1/4 →
      (K:ℝ)*s^2 ≤ 1 →
      walk (rates v K) s (bendIndex v K) 0 A ≤
        D*(1+A)^2 * exp (s*A - intrinsic v*root3 K - 5/6*log (K+1:ℝ)) := by
  obtain ⟨D,d,b⟩ := spectral h
  obtain ⟨L,t⟩ := eventually_atTop.mp (b.and
    ((spanWide h).and ((heightTop h).eventually (eventually_ge_atTop 1))))
  let c := intrinsic v
  let V := exp (16*L+c*root3 L+5/6*log (L+1:ℝ))
  let W := D*exp (remainder v)
  refine ⟨max V W, lt_max_of_lt_left (exp_pos _),?_⟩
  intro K A s a z u small
  have p := zero_le_one.trans a
  rcases le_total K L with k|k
  · have q : (K:ℝ) ≤ L := Nat.cast_le.mpr k
    refine (shortSlots h K p z u).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_right
      ((le_max_left V W).trans (le_mul_of_one_le_right (lt_max_of_lt_left
        (show 0 < V from exp_pos _)).le (one_le_pow₀ (le_add_of_nonneg_right p))))
      (exp_pos _).le)
    unfold V c
    rw [←exp_add,exp_le_exp]
    linarith only [q,mul_le_mul_of_nonneg_left (rootMono (Nat.cast_nonneg K) q) (intrinsicNN h),
      log_le_log (by positivity : (0:ℝ)<K+1) (add_le_add_left q 1)]
  obtain ⟨w,⟨pk,e,_⟩,r⟩ := t K k
  refine (w s A z p small).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (le_max_right V W) (sq_nonneg _)) (exp_pos _).le)
  unfold W
  rw [mul_right_comm D (exp (remainder v)),mul_assoc (D * (1 + A)^2), ←exp_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact exp_le_exp.mpr (by linarith only [exactCost h pk e r,powerPrice h pk,mul_nonneg z p])

end
end TripleBend
#print axioms TripleBend.quadratic
