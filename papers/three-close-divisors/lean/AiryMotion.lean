import AiryTravel

/-! Uniform transport estimate for every one-step shift and scale satisfying
the speed and width constraints. -/
noncomputable section
open Real Set MeasureTheory
namespace AiryODE

variable {Ω : Type*} [MeasurableSpace Ω] {L w W α A M : ℝ}

/-- In scaled space t, the new coordinate differs from the old one by at
most L h² on the next support, and the old half-width lies in [w,W]. -/
theorem transport_step (hL : 0 ≤ L) (hw : 0 < w) (hW : w ≤ W) (hp : 0 < α)
    (ha : 0 < A) (hm : 0 ≤ M) :
    ∃ K E δ : ℝ, 0 < K ∧ 0 < E ∧ 0 < δ ∧
    ∀ (μ : Measure Ω) [IsProbabilityMeasure μ] (Z : Ω → ℝ) (a : ℝ),
      Law μ Z a A M → α ≤ a → ∀ h ∈ Ioc (0:ℝ) δ, ∀ r ∈ Icc w W,
      ∀ t : ℝ, |t| ≤ 1 → ∀ d : ℝ, |d| ≤ L*h^2 →
      exp (-E*h^2)*bump K t ≤ ∫ x, bump K (t + offset d (h/r) Z x) ∂μ := by
  let v := W⁻¹^2*α
  have pw := hw.trans_le hW
  have vp : 0 < v := by unfold v; positivity
  let K := 1 + (2*L+1)/v
  have k1 : 1 ≤ K := by unfold K;apply le_add_of_nonneg_right; positivity
  have kp := zero_lt_one.trans_le k1
  have curved : 2*L+1 ≤ (4*K-1)*v := by
    have g : (2*L+1)/v ≤ 4*K-1 := by unfold K;linarith [show 0 ≤ (2*L+1)/v by positivity]
    exact (div_le_iff₀ vp).mp g
  have wp : 0 < moveVar L A w := by unfold moveVar;positivity
  let U := moveLoss K L (moveVar L A w)
  have up : 0 < U := moveLoss_pos kp hL wp
  let p := fun x : ℝ => max (priceB K*moveThird L M w*x) (U*x^2)
  have c : Continuous p := by unfold p;fun_prop
  have e : p 0 < 1/2 := by norm_num [p]
  obtain ⟨δ,hδ,q⟩ := Metric.eventually_nhds_iff.mp
    (c.continuousAt (x := 0) |>.eventually (gt_mem_nhds e))
  refine ⟨K,2*U,min 1 (δ/2),kp,by positivity,by positivity,?_⟩
  intro μ inst Z a law ar h hh r hr t ht d hd
  have h0 := hh.1
  have u := le_min_iff.mp hh.2
  have a1 : p h < 1/2 := q (show dist h 0 < δ by
    rw [Real.dist_eq,sub_zero,abs_of_pos h0]; linarith [u.2])
  have y := max_le_iff.mp a1.le
  have pr := hw.trans_le hr.1
  have m := moving_moments h0 u.1 hd hw hr.1 law.upper law.pos hm
  have j := moving_variance h0 pr hr.2 ar hp d
  have err : priceB K*(4*|d|^3+4*(h/r)^3*M) ≤ h^2 := by
    refine (mul_le_mul_of_nonneg_left m.2 (priceB_pos kp).le).trans ?_
    linarith only [mul_le_mul_of_nonneg_right y.1 (sq_nonneg h),sq_nonneg h]
  rw [show -(2*U)*h^2 = -2*(U*h^2) by ring]
  exact (moving k1 ht hL wp curved hd j m.1 err y.2).trans
    (bump_mean law kp ht d (div_pos h0 pr))

#print axioms transport_step
end AiryODE
