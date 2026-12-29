import Pairs
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

noncomputable section
open MeasureTheory Filter
namespace DeltaLimit

private def q (a : ℝ) := a ^ (-(17/16) : ℝ)
private lemma tri {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    1/(a*b*c^(1/8:ℝ)) ≤ q a*q b + q a*q c + q b*q c := by
  unfold q
  let x := 1/(a*b*c^(1/8:ℝ))
  have hx : 0 < x := by unfold x; positivity
  have h (u v : ℝ) (hu : 0 < u) (hv : 0 < v)
      (hle : 16*Real.log a + 16*Real.log b + 2*Real.log c ≥
        17*Real.log u + 17*Real.log v) :
      x ≤ u ^ (-(17/16) : ℝ) * v ^ (-(17/16) : ℝ) := by
    apply (Real.log_le_log_iff hx (by positivity)).mp
    unfold x
    rw [Real.log_div one_ne_zero (by positivity), Real.log_one,
      Real.log_mul (by positivity) (by positivity), Real.log_mul ha.ne' hb.ne',
      Real.log_mul (by positivity) (by positivity), Real.log_rpow hc,
      Real.log_rpow hu, Real.log_rpow hv]
    linarith
  by_cases h₁ : 17*Real.log a + 17*Real.log b ≤
      16*Real.log a + 16*Real.log b + 2*Real.log c
  · exact (h a b ha hb h₁).trans (le_add_of_le_of_nonneg
      (le_add_of_nonneg_right (by positivity)) (by positivity))
  by_cases h₂ : 17*Real.log a + 17*Real.log c ≤
      16*Real.log a + 16*Real.log b + 2*Real.log c
  · exact (h a c ha hc h₂).trans (le_add_of_le_of_nonneg
      (le_add_of_nonneg_left (by positivity)) (by positivity))
  exact (h b c hb hc (by linarith)).trans (le_add_of_nonneg_left (by positivity))

private def r (u : ℝ) := q (1+‖u‖)
private lemma ri : Integrable r :=
  integrable_one_add_norm (E := ℝ) (r := 17/16) (by simp; norm_num)
private lemma rn (u) : 0 ≤ r u := by unfold r q; positivity
private lemma evenr (u) : r (-u) = r u := by simp [r]
private lemma rc : Continuous r := by
  unfold r q
  exact Continuous.rpow_const (by fun_prop) (fun x => Or.inl (by positivity))

private def shear (p : ℝ × ℝ) :=
  r p.1 * (r (p.2 - p.1) + r (p.2 + p.1))

private lemma shearInt : Integrable shear plane := by
  have hc : Continuous shear := by
    exact (rc.comp continuous_fst).mul ((rc.comp (continuous_snd.sub continuous_fst)).add
      (rc.comp (continuous_snd.add continuous_fst)))
  apply (integrable_prod_iff hc.aestronglyMeasurable).mpr
  constructor
  · exact Eventually.of_forall fun x =>
      ((ri.comp_sub_right x).add (ri.comp_add_right x)).const_mul (r x)
  apply (ri.mul_const ((∫ y, r y) + ∫ y, r y)).congr
  filter_upwards with x
  have nn (y : ℝ) : 0 ≤ shear (x,y) := mul_nonneg (rn _) (add_nonneg (rn _) (rn _))
  simp_rw [Real.norm_of_nonneg (nn _)]
  unfold shear
  dsimp
  rw [integral_const_mul, integral_add (ri.comp_sub_right x) (ri.comp_add_right x),
    integral_sub_right_eq_self, integral_add_right_eq_self]

def kernel (p : ℝ × ℝ) : ℝ :=
  1 / ((1+‖p.1‖)*(1+‖p.2‖)*(1+‖‖p.1‖-‖p.2‖‖)^(1/8:ℝ))

lemma kernel_int : Integrable kernel plane := by
  have hc : Continuous kernel := by
    unfold kernel
    fun_prop (disch := intros; positivity)
  apply (((ri.mul_prod ri).add shearInt).add shearInt.swap).mono'
    hc.aestronglyMeasurable
  filter_upwards with p
  obtain ⟨u,v⟩ := p
  rw [Real.norm_of_nonneg (show 0 ≤ kernel (u,v) by unfold kernel; positivity)]
  have h (x y : ℝ) : r (‖x‖-‖y‖) ≤ r (y-x) + r (y+x) := by
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    rcases le_total 0 x with hx|hx <;> rcases le_total 0 y with hy|hy
    · rw [abs_of_nonneg hx, abs_of_nonneg hy, ← neg_sub y x, evenr]
      exact le_add_of_nonneg_right (rn _)
    · rw [abs_of_nonneg hx, abs_of_nonpos hy, sub_neg_eq_add, add_comm]
      exact le_add_of_nonneg_left (rn _)
    · rw [abs_of_nonpos hx, abs_of_nonneg hy, show -x-y = -(y+x) by ring, evenr]
      exact le_add_of_nonneg_left (rn _)
    · rw [abs_of_nonpos hx, abs_of_nonpos hy, neg_sub_neg]
      exact le_add_of_nonneg_right (rn _)
  refine (tri (a := 1+‖u‖) (b := 1+‖v‖) (c := 1+‖‖u‖-‖v‖‖)
    (by positivity) (by positivity) (by positivity)).trans ?_
  have h' := h v u
  rw [← neg_sub ‖u‖ ‖v‖, evenr] at h'
  exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left (h u v) (rn u)))
    (mul_le_mul_of_nonneg_left h' (rn v))
end DeltaLimit
