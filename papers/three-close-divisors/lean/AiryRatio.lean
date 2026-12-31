import AiryEnvelope

/-! Dilation comparison at a jump of any size within a compact scale interval. -/
noncomputable section
open Set Real
namespace AiryODE

theorem scale_derivative {l b : ℝ} (hl : 0 < l) (hlb : l ≤ b) :
    ∃ D : ℝ, 0 < D ∧ ∀ r ∈ Icc l b, ∀ y > 0,
      |G (r*y)*y / F (r*y)| ≤ D * weight l y := by
  obtain ⟨C,hc,h⟩ := log_bound
  have w := Wt_pos (hl.le.trans hlb)
  have v := Wt_pos (inv_nonneg.mpr hl.le)
  refine ⟨(C * Wt b / l) * (32 * Wt l⁻¹), by positivity,?_⟩
  intro r hr y hy
  have hp := hl.trans_le hr.1
  have ht := mul_pos hp hy
  have hf := F_pos ht
  have a : l * (|G (r*y)| * y) ≤ C * (Wt b * Wt y) * F (r*y) := by
    calc
      _ ≤ (r*y) * |G (r*y)| := by
        rw [mul_comm r y,mul_assoc,mul_comm y,← mul_assoc]
        linarith only [mul_le_mul_of_nonneg_right hr.1 (mul_nonneg (abs_nonneg (G (r*y))) hy.le)]
      _ ≤ _ := (h _ ht.le).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left ((Wt_mul hp.le hy.le).trans
          (mul_le_mul_of_nonneg_right (Wt_mono hp.le hr.2) (Wt_pos hy.le).le)) hc.le) hf.le)
  rw [weight, mul_assoc (C * Wt b / l), mul_div_cancel₀ _ (by positivity : (32:ℝ)*Wt l⁻¹ ≠ 0),
    abs_div,abs_mul,abs_of_pos hy,abs_of_pos hf,div_le_iff₀ hf]
  field_simp
  linarith only [a]

theorem variation {l b : ℝ} (hl : 0 < l) (hlb : l ≤ b) :
    ∃ D : ℝ, 0 < D ∧ ∀ r ∈ Icc l b, ∀ s ∈ Icc l b, ∀ y ≥ 0,
      exp (-(D* |s-r|) * weight l y) * F (r*y) ≤ F (s*y) := by
  obtain ⟨D,hd,d⟩ := scale_derivative hl hlb
  refine ⟨D,hd,?_⟩
  intro r hr s hs y hy
  rcases hy.eq_or_lt with rfl|hy
  · simp
  have pos (t : ℝ) (ht : t ∈ Icc l b) := F_pos (mul_pos (hl.trans_le ht.1) hy)
  let L := fun t => log (F (t*y))
  have der (t : ℝ) (ht : t ∈ Icc l b) : HasDerivAt L (G (t*y)*y/F (t*y)) t := by
    have a := (dF (t*y)).comp t ((hasDerivAt_id' t).mul_const y)
    rw [one_mul] at a
    exact a.log (pos t ht).ne'
  have ordered (u v : ℝ) (hu : u ∈ Icc l b) (hv : v ∈ Icc l b) (h : u ≤ v) :
      |L v - L u| ≤ D * weight l y * |v-u| := by
    rcases h.eq_or_lt with rfl|h
    · simp
    obtain ⟨t,ht,e⟩ := chord h (v := fun x => G (x*y)*y/F (x*y)) (u := L)
      (fun x hx => der x ⟨hu.1.trans hx.1,hx.2.trans hv.2⟩)
    rw [e,abs_mul]
    exact mul_le_mul_of_nonneg_right (d t ⟨hu.1.trans ht.1.le,ht.2.le.trans hv.2⟩ y hy)
      (abs_nonneg _)
  have e : |L s - L r| ≤ D * weight l y * |s-r| := by
    rcases le_total r s with h|h
    · exact ordered _ _ hr hs h
    · rw [abs_sub_comm, abs_sub_comm s]
      exact ordered _ _ hs hr h
  have a : -(D* |s-r|) * weight l y + L r ≤ L s := by
    linarith only [(abs_le.mp e).1]
  have q := exp_le_exp.mpr a
  unfold L at q
  rwa [exp_add,exp_log (pos r hr), exp_log (pos s hs)] at q

#print axioms variation
end AiryODE
