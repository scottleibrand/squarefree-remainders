import ProfilePolynomial
import ProfileBias

/-! Recover the fair-bit Fourier profile from joint moments,
uniformly on each frequency band, to any prescribed accuracy. -/
noncomputable section
open Finset Real DeltaLimit
namespace DivisorProfile

lemma exp_compare {z w : ℂ} (hw : ‖Complex.exp w‖ ≤ 1) (h : ‖z-w‖ ≤ 1) :
    ‖Complex.exp z - Complex.exp w‖ ≤ 2 * ‖z-w‖ := by
  have id : Complex.exp z - Complex.exp w =
      Complex.exp w * (Complex.exp (z-w) - 1) := by
    rw [mul_sub,← Complex.exp_add,add_sub_cancel,mul_one]
  rw [id,norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) hw).trans (Complex.norm_exp_sub_one_le h)

lemma frequency {u R : ℝ} (h : |u| ≤ R) : |2*π*u| ≤ 2*π*R := by
  rw [abs_mul,abs_of_pos (by positivity : 0 < 2*π)]
  exact mul_le_mul_of_nonneg_left h (by positivity)

theorem pieces_approx {R ε : ℝ} (hR : 0 < R) (he : 0 < ε) (he' : ε ≤ 1) :
    ∃ F : Space → ℝ → ℂ, Continuous (fun z : Space × ℝ => F z.1 z.2) ∧
      ∀ a : Pieces, ∀ u, |u| ≤ R → ‖a.spectrum u - F (a.state) u‖ ≤ ε := by
  let δ := ε / (4*π*R + 1)
  have hδ : 0 < δ := by unfold δ; positivity
  have hd : δ ≤ 1 := (div_le_one (by positivity : 0 < 4*π*R + 1)).mpr
    (he'.trans (le_add_of_nonneg_left (by positivity)))
  obtain ⟨F,hF,h⟩ := weighted_polynomial _ (slope_continuous hδ hd) hR
    (by positivity : 0 < ε/4)
  refine ⟨fun s u => Complex.exp (F s u),hF.cexp,?_⟩
  intro a u hu
  have d : δ * |2*π*u| ≤ ε/2 := by
    refine (mul_le_mul_of_nonneg_left (frequency hu) hδ.le).trans ?_
    unfold δ
    field_simp
    linarith
  let w := ∑ p ∈ a.indices, logSlope δ (u * a.size p) * ↑(u * a.size p)
  have eq : biasedProduct δ a u = Complex.exp w := by
    rw [biasedProduct,Complex.exp_sum]
    exact prod_congr rfl fun p _ => (slope_exp hδ hd _).symm
  have hw : ‖Complex.exp w‖ ≤ 1 := by
    rw [← eq, biasedProduct,norm_prod]
    exact prod_le_one₀ (fun _ _ => norm_nonneg _) (fun _ _ => biased_unit hδ hd _ _)
  have ht : ‖F (a.state) u - w‖ ≤ ε/4 := h a u hu
  refine (norm_sub_le_norm_sub_add_norm_sub _ (biasedProduct δ a u) _).trans ?_
  refine (add_le_add ((biased_error a hδ hd u).trans d) ?_).trans
    (by linarith : ε/2 + 2*(ε/4) ≤ ε)
  rw [eq,norm_sub_rev]
  exact (exp_compare hw (ht.trans (by linarith))).trans (mul_le_mul_of_nonneg_left ht zero_le_two)

theorem simple_approx {R ε : ℝ} (hR : 0 < R) (he : 0 < ε) (he' : ε ≤ 1) :
    ∃ F : Space → ℝ → ℂ, Continuous (fun z : Space × ℝ => F z.1 z.2) ∧
      ∀ x n, Valid x n → ∀ u, |u| ≤ R → ‖simple x n u - F (point x n) u‖ ≤ ε := by
  obtain ⟨F,hF,h⟩ := pieces_approx hR he he'
  exact ⟨F,hF,fun _ _ hxn => h (Pieces.ofPrimes hxn)⟩

#print axioms pieces_approx

theorem profile_approx {R ε : ℝ} (hR : 0 < R) (he : 0 < ε) (he' : ε ≤ 1) :
    ∃ F : Space → ℝ → ℂ, Continuous (fun z : Space × ℝ => F z.1 z.2) ∧
      ∀ x n, Valid x n → ∀ u, |u| ≤ R →
        ‖F (point x n) u‖ ≤ 2 ∧
        ‖phi n (log x)⁻¹ u - F (point x n) u‖ ≤
          ε + (3*(2*π*R)) * (1 - moment x n 0) := by
  obtain ⟨F,hF,h⟩ := simple_approx hR he he'
  refine ⟨F,hF,?_⟩
  intro x n hxn u hu
  have hs := h x n hxn u hu
  constructor
  · rw [norm_sub_rev] at hs
    exact (norm_le_norm_sub_add _ (simple x n u)).trans
      ((add_le_add (hs.trans he') (simple_unit _ _ _)).trans_eq (by norm_num))
  refine (norm_sub_le_norm_sub_add_norm_sub _ (simple x n u) _).trans ?_
  rw [add_comm]
  exact add_le_add hs ((simple_error hxn u).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (frequency hu) (by norm_num))
      (sub_nonneg.mpr (moment_mem hxn 0).2)))

#print axioms profile_approx
end DivisorProfile
