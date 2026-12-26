import LawGrowth
import ShiftErdos

/-! Scale the abstract estimate for square divisors. Cut the product
at R^(286k) and pay for rounded counts up to R^(423k). -/
namespace PairBound.Law
open Finset Real WeightedGap Correlation
open scoped Classical
noncomputable section

variable {P Q A U : Finset ℕ} {p t m k N X b d z T Y : ℕ} {f : Masks} {F G : Test} {B C α : ℝ}

variable {R j : ℕ}

lemma price_eq (kp : 1 ≤ k) (rp : 1 ≤ R) :
    ((↑(R^(423*k):ℕ):ℝ))^slope k = (R:ℝ)^(423*k+1) := by
  have p : (0:ℝ) < ↑(423*k:ℕ) := by positivity
  rw [Nat.cast_pow,← rpow_natCast_mul (by positivity)]
  have e : (↑(423*k:ℕ):ℝ)*slope k = (↑(423*k+1:ℕ):ℝ) := by
    rw [Nat.cast_add,Nat.cast_one]
    unfold slope slack
    field_simp
  rw [e,rpow_natCast]

lemma cost_tail (kp : 1 ≤ k) (rp : 1 ≤ R) (h : R^(286*k) < d) :
    (R:ℝ)^(286*k-1) ≤ (d:ℝ)^(2-slope k) := by
  obtain ⟨a,b⟩ := slack_bounds kp
  have r : (1:ℝ) ≤ R := by exact_mod_cast rp
  have t : (R:ℝ)^(286*k) ≤ d := by exact_mod_cast h.le
  apply le_trans _ (rpow_le_rpow (by positivity) t (by unfold slope;linarith))
  rw [← rpow_natCast_mul (by positivity),← rpow_natCast R (286*k-1)]
  apply rpow_le_rpow_of_exponent_le r
  rw [Nat.cast_sub (by omega : 1 ≤ 286*k),Nat.cast_one]
  unfold slope slack
  have l : ((286*k:ℕ):ℝ) ≤ (↑(423*k:ℕ):ℝ) := by exact_mod_cast (by omega : 286*k ≤ 423*k)
  have p : (0:ℝ) < ↑(423*k:ℕ) := by positivity
  field_simp
  linarith

theorem funds (kp : 1 ≤ k) (rp : 1 ≤ R) (nx : N ≤ R^(709*k)) :
    Funds 2 N (R^(286*k)) (R^(423*k)) ((R:ℝ)^(423*k+1)) (slope k) := by
  have a := (slack_bounds kp).1
  refine ⟨by positivity,?_,?_⟩
  · intro d dp small
    rw [one_le_div (by positivity),← price_eq kp rp]
    exact rpow_le_rpow (by positivity) (Nat.cast_le.mpr small) (by unfold slope;linarith)
  intro d h
  have dp : 0 < d := by omega
  have u := cost_tail kp rp h
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    _ ≤ (R:ℝ)^(709*k)*(d:ℝ)^slope k :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast nx) (by positivity)
    _ = (R:ℝ)^(423*k+1)*((R:ℝ)^(286*k-1)*(d:ℝ)^slope k) := by
      rw [← mul_assoc,← pow_add,show 423*k+1+(286*k-1)=709*k by omega]
    _ ≤ (R:ℝ)^(423*k+1)*((d:ℝ)^(2-slope k)*(d:ℝ)^slope k) := by gcongr
    _ = _ := by rw [← Real.rpow_add (by positivity),sub_add_cancel,rpow_two]

end
end PairBound.Law
