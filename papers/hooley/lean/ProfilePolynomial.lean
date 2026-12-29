import ProfileState
import Mathlib.Topology.ContinuousMap.Weierstrass

/-! A polynomial charges each prime proportionally to its normalized log.
The approximation error therefore stays bounded as the number of factors
increases. Both the test frequency and all moments may vary. -/
noncomputable section
open Finset Real
namespace DivisorProfile

def aggregate (P : Polynomial ℝ) (s : Space) (u : ℝ) :=
  ∑ j ∈ range (P.natDegree + 1), P.coeff j * u^(j+1) * (s j : ℝ)

lemma aggregate_cont (P : Polynomial ℝ) :
    Continuous (fun z : Space × ℝ => aggregate P z.1 z.2) := by
  unfold aggregate
  refine continuous_finsetSum _ fun j _ => ?_
  exact (continuous_const.mul (continuous_snd.pow _)).mul
    (((continuous_apply j).comp continuous_fst).subtype_val)

lemma aggregate_eq {x n : ℕ} (h : Valid x n) (P : Polynomial ℝ) (u : ℝ) :
    aggregate P (point x n) u =
      ∑ p ∈ n.primeFactors, P.eval (u * ratio x p) * (u * ratio x p) := by
  simp only [aggregate,point_val h,moment,mul_sum,Polynomial.eval_eq_sum_range,sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun p _ => sum_congr rfl fun j _ => by
    rw [mul_pow,pow_succ,pow_succ]
    ring

/-- Uniform approximation of a complex-valued slope after summation. -/
theorem weighted_polynomial (g : ℝ → ℂ) (hg : Continuous g)
    {R ε : ℝ} (hR : 0 < R) (he : 0 < ε) :
    ∃ F : Space → ℝ → ℂ, Continuous (fun y : Space × ℝ => F y.1 y.2) ∧
      ∀ x n, Valid x n → ∀ u, |u| ≤ R →
        ‖F (point x n) u -
          ∑ p ∈ n.primeFactors, g (u * ratio x p) * ↑(u * ratio x p)‖ ≤ ε := by
  let d := ε/(2*R)
  have hd : 0 < d := by unfold d; positivity
  obtain ⟨P,hP⟩ := exists_polynomial_near_of_continuousOn (-R) R
    (fun t => (g t).re) (Complex.continuous_re.comp hg).continuousOn d hd
  obtain ⟨Q,hQ⟩ := exists_polynomial_near_of_continuousOn (-R) R
    (fun t => (g t).im) (Complex.continuous_im.comp hg).continuousOn d hd
  let H := fun t => (↑(P.eval t) : ℂ) + ↑(Q.eval t) * Complex.I
  have near (t : ℝ) (ht : |t| ≤ R) : ‖H t - g t‖ ≤ 2*d := by
    have m : t ∈ Set.Icc (-R) R := abs_le.mp ht
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    simp only [H,Complex.sub_re,Complex.add_re,Complex.ofReal_re,Complex.mul_I_re,
      Complex.ofReal_im,neg_zero,add_zero,Complex.sub_im,Complex.add_im,Complex.mul_I_im,
      zero_add]
    linarith [hP t m,hQ t m]
  refine ⟨fun s u => ↑(aggregate P s u) + ↑(aggregate Q s u) * Complex.I,
    (Complex.continuous_ofReal.comp (aggregate_cont P)).add
      ((Complex.continuous_ofReal.comp (aggregate_cont Q)).mul continuous_const),?_⟩
  intro x n h u hu
  have id : (↑(aggregate P (point x n) u):ℂ) +
      ↑(aggregate Q (point x n) u) * Complex.I =
      ∑ p ∈ n.primeFactors, H (u*ratio x p) * ↑(u * ratio x p) := by
    rw [aggregate_eq h,aggregate_eq h,Complex.ofReal_sum,Complex.ofReal_sum,
      sum_mul,← sum_add_distrib]
    exact sum_congr rfl fun p _ => by unfold H; push_cast; ring
  dsimp only
  rw [id,← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  refine le_trans ?_ (mul_le_of_le_one_right he.le (first h))
  rw [mul_sum]
  refine sum_le_sum fun p hp => ?_
  obtain ⟨lo,hi⟩ := ratio_mem h hp
  have a : |u*ratio x p| ≤ R*ratio x p := by
    rw [abs_mul,abs_of_nonneg lo]
    exact mul_le_mul_of_nonneg_right hu lo
  rw [← sub_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  refine (mul_le_mul (near _ (a.trans (mul_le_of_le_one_right hR.le hi))) a
    (abs_nonneg _) (by positivity)).trans_eq ?_
  unfold d
  field_simp

#print axioms weighted_polynomial
end DivisorProfile
