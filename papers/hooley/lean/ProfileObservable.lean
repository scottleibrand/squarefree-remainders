import ProfileSupport
import ProfilePeak

/-! Two observables of a bounded band: the square of its inverse peak
and the product of the absolute transforms at two specified frequencies. -/
noncomputable section
open Real Filter Topology DeltaLimit
namespace DivisorProfile

structure BandTest (R : ℝ) where
  eval : (ℝ → ℂ) → ℝ
  cost : ℝ
  pos : 0 < cost
  cont : ∀ F : Space → ℝ → ℂ, Continuous (fun z : Space × ℝ => F z.1 z.2) →
    Continuous (fun s => eval (F s))
  compare : ∀ f g : ℝ → ℂ, Continuous f → Continuous g → ∀ r : ℝ, 0 ≤ r →
    (∀ u, |u| ≤ R → ‖f u‖ ≤ 1 ∧ ‖g u‖ ≤ 2 ∧ ‖f u - g u‖ ≤ r) →
      |eval f - eval g| ≤ cost * r

variable {R : ℝ}

def peakTest (hR : 0 < R) : BandTest R where
  eval f := peak R f ^ 2
  cost := 12 * R^2
  pos := by positivity
  cont := fun _ hF => (peak_cont hR hF).pow 2
  compare f g hf hg r hr h := by
    have d := peak_diff hR.le hr hf hg fun u hu => (h u hu).2.2
    have sf := peak_bound hR.le zero_le_one (fun u hu => (h u hu).1)
    have sg := peak_bound hR.le zero_le_two (fun u hu => (h u hu).2.1)
    have s : |peak R f + peak R g| ≤ 6*R := by
      rw [abs_of_nonneg (add_nonneg (peak_nn hR.le hf) (peak_nn hR.le hg))]
      linarith
    rw [sq_sub_sq,abs_mul]
    exact (mul_le_mul s d (abs_nonneg _) (by positivity)).trans_eq (by ring)

def pairTest {u v : ℝ} (hu : |u| ≤ R) (hv : |v| ≤ R) : BandTest R where
  eval f := ‖f u‖ * ‖f v‖
  cost := 3
  pos := by norm_num
  cont F hF := (hF.comp (continuous_id.prodMk continuous_const)).norm.mul
    (hF.comp (continuous_id.prodMk continuous_const)).norm
  compare f g _ _ r hr h := by
    have a := h u hu
    have b := h v hv
    calc
      _ ≤ |‖f u‖*‖f v‖ - ‖f u‖*‖g v‖| + |‖f u‖*‖g v‖ - ‖g u‖*‖g v‖| :=
        abs_sub_le _ _ _
      _ ≤ 1*r + r*2 := by
        rw [← mul_sub,← sub_mul,abs_mul,abs_mul,abs_of_nonneg (norm_nonneg (f u)),
          abs_of_nonneg (norm_nonneg (g v))]
        exact add_le_add (mul_le_mul a.1 ((abs_norm_sub_norm_le _ _).trans b.2.2)
          (abs_nonneg _) zero_le_one) (mul_le_mul ((abs_norm_sub_norm_le _ _).trans a.2.2)
            b.2.1 (norm_nonneg _) hr)
      _ = _ := by ring

theorem BandTest.approx (T : BandTest R) (hR : 0 < R) {ε : ℝ} (he : 0 < ε) :
    ∃ g : Space → ℝ, Continuous g ∧ ∀ s f, Supported s f → |T.eval f - g s| ≤ ε := by
  have hp := T.pos
  obtain ⟨F,hF,h⟩ := shared_approx hR (lt_min zero_lt_one (div_pos he hp)) (min_le_left _ _)
  refine ⟨fun s => T.eval (F s),T.cont F hF,fun s f hs => ?_⟩
  have b : T.cost * min 1 (ε / T.cost) ≤ ε := by
    exact (mul_le_mul_of_nonneg_left (min_le_right _ _) hp.le).trans_eq (by field_simp)
  exact (T.compare f (F s) hs.cont (hF.comp (continuous_const.prodMk continuous_id)) _
    (by positivity) (fun u hu => ⟨hs.bound _,h s f hs _ hu⟩)).trans b

#print axioms peakTest
#print axioms pairTest
#print axioms BandTest.approx
end DivisorProfile
