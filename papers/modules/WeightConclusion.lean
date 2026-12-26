import WeightLaw

namespace WeightStatement
open WeightCounts Real
noncomputable section

lemma shape : parabola := by
  intro η ep
  let a := 8/π^2
  have ap : 0 < a := by unfold a;positivity
  have half : 0 < η/2 := by positivity
  obtain ⟨J,_,h⟩ := two_parts half
  obtain ⟨K,gt⟩ := exists_nat_gt (a/(η/2))
  refine ⟨J+K+2,by omega,?_⟩
  intro L k big lo hi t
  have l : 0 < L := by omega
  have hl : 0 < (L:ℝ)-1 := sub_pos.mpr (by exact_mod_cast show 1 < L by omega)
  have le : k ≤ L := by omega
  have b : 0 < (L.choose k:ℝ) := Nat.cast_pos.mpr (Nat.choose_pos le)
  have d : (possible L k:ℝ) ≤ L.choose k := by
    rw [(WeightCounts.exact L k).2 (by omega),Nat.cast_le]
    exact Nat.sub_le ..
  have u : |(successes L k:ℝ)/L.choose k - a*((possible L k:ℝ)/L.choose k)| ≤ η/2 := by
    rw [← mul_div_assoc,← sub_div,abs_div,abs_of_pos b,div_le_iff₀ b,mul_comm a]
    exact (h L k (by omega) lo hi).2.trans (mul_le_mul_of_nonneg_left d half.le)
  have v : |a*((possible L k:ℝ)/L.choose k) - a*(2*t-t^2)| ≤ η/2 := by
    rw [← mul_sub,exact_ratio (by omega) (by omega)]
    change |a*(2*t-t^2+t*(1-t)/((L:ℝ)-1) - (2*t-t^2))| ≤ _
    have tl : 0 ≤ t := by unfold t;positivity
    have th : t ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast le)
    have e : t*(1-t) ≤ 1 := (mul_le_of_le_one_right tl (by linarith)).trans th
    rw [add_sub_cancel_left,abs_of_nonneg (mul_nonneg ap.le (div_nonneg
      (mul_nonneg tl (sub_nonneg.mpr th)) hl.le)),← mul_div_assoc,div_le_iff₀ hl]
    refine (mul_le_of_le_one_right ap.le e).trans ?_
    rw [mul_comm (η/2),← div_le_iff₀ half]
    exact gt.le.trans (le_sub_iff_add_le.mpr (by exact_mod_cast show K+1 ≤ L by omega))
  exact (abs_sub_le _ _ _).trans ((add_le_add u v).trans (by linarith))

theorem result : conclusion := ⟨WeightCounts.exact,prediction,shape⟩
#print axioms result
end
end WeightStatement
