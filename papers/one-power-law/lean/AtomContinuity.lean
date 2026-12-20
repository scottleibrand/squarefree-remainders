import AtomAtZero

namespace LocalLaw
open Finset Filter Real Spread ShiftGap Representation
open scoped Classical Topology
noncomputable section
variable {B D N M W T X p q k r a b i n : ℕ} {z v ε δ η τ C : ℝ} {S J U V : Finset ℕ}
  {f g h : ℕ → ℝ} {A : ℕ → Finset ℕ}

lemma hist_band (D : ℕ) (z η : ℝ) :
    histogram D (z+η) - histogram D (z-η) ≤ freq D (modulus D).totient allIdx z η / 2 := by
  rw [hist_eq,hist_eq,circle,circle,← sub_div,← sub_div,← sum_sub_distrib,freq]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  intro n _
  rw [band,score_eq,below,below]
  generalize model D (modulus D).totient 1 n = x
  by_cases lo : x ≤ z-η
  · rw [yes lo]
    exact (sub_nonpos.mpr (flag_le_one _)).trans (nn _)
  by_cases big : x ≤ z+η
  · rw [yes big,no lo,yes (show |x-z| ≤ η from abs_le.mpr (by constructor <;> linarith))]
    simp
  rw [no big,no lo,sub_zero]
  exact nn _

lemma thin_band (zp : 0 < z) (ep : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ law (z+η) - law (z-η) < ε := by
  obtain ⟨η,yp,L,bd⟩ := finite_diffuse unconditional.2.2.2 zp ε ep
  refine ⟨η,yp,lt_of_le_of_lt ?_ (show ε/2 < ε by linarith)⟩
  apply le_of_tendsto ((hist_limit (z+η)).sub (hist_limit (z-η)))
  filter_upwards [eventually_ge_atTop L] with D ge
  exact (hist_band D z η).trans
    (div_le_div_of_nonneg_right (bd D ge _ (common_cycle D)) (by norm_num))

lemma thin_right (zn : 0 ≤ z) (ep : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ law (z+η) < law z + ε := by
  rcases zn.eq_or_lt with e|zp
  · subst z
    simpa using right_zero ep
  obtain ⟨η,yp,h⟩ := thin_band zp ep
  exact ⟨η,yp,by linarith only [h,law_mono (sub_le_self z yp.le)]⟩

theorem law_continuous : ContinuousOn law (Set.Ici 0) := by
  apply Metric.continuousOn_iff.mpr
  intro z zn ε ep
  rcases (Set.mem_Ici.mp zn).eq_or_lt with e|zp
  · subst z
    obtain ⟨η,yp,b⟩ := right_zero ep
    refine ⟨η,yp,?_⟩
    intro x xn le
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (Set.mem_Ici.mp xn)] at le
    rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr (law_mono (Set.mem_Ici.mp xn)))]
    linarith only [law_mono le.le,b]
  obtain ⟨η,yp,h⟩ := thin_band zp ep
  refine ⟨η,yp,?_⟩
  intro x _ le
  rw [Real.dist_eq,abs_lt] at le ⊢
  have a := law_mono (show z-η ≤ x by linarith)
  have b := law_mono (show x ≤ z+η by linarith)
  have l := law_mono (show z-η ≤ z by linarith)
  have u := law_mono (show z ≤ z+η by linarith)
  constructor <;> linarith

end
end LocalLaw
