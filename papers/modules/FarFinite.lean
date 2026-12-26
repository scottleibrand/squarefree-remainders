import FarExcess

/-! Uniform comparison in terms of the two thresholds and the available modular estimate. -/
namespace PairBound.Law.Far
open Finset Real WeightedGap Correlation Filter
open scoped Classical
noncomputable section

variable {P Q A U : Finset ℕ} {p t m k N X b d z T Y : ℕ} {f : Masks} {F G : Test} {B C α : ℝ}
variable {R j q r n n' a c i w l : ℕ} {S H : Finset ℕ}

lemma cost_tail (gap : 3*T ≤ 2*(423*k)) (tp : 0 < T) (kp : 1 ≤ k) (rp : 1 ≤ R) (h : R^(T) < d) :
    (R:ℝ)^(T-1) ≤ (d:ℝ)^(2-slope k) := by
  obtain ⟨a,b⟩ := slack_bounds kp
  have r : (1:ℝ) ≤ R := by exact_mod_cast rp
  have t : (R:ℝ)^(T) ≤ d := by exact_mod_cast h.le
  apply le_trans _ (rpow_le_rpow (by positivity) t (by unfold slope;linarith))
  rw [← rpow_natCast_mul (by positivity),← rpow_natCast R (T-1)]
  apply rpow_le_rpow_of_exponent_le r
  rw [Nat.cast_sub (by omega : 1 ≤ T),Nat.cast_one]
  unfold slope slack
  have l : ((T:ℕ):ℝ) ≤ (↑(423*k:ℕ):ℝ) := by exact_mod_cast (by omega : T ≤ 423*k)
  have p : (0:ℝ) < ↑(423*k:ℕ) := by positivity
  field_simp
  linarith

theorem funds (gap : 3*T ≤ 2*(423*k)) (tp : 0 < T) (kp : 1 ≤ k) (rp : 1 ≤ R) (nx : N ≤ R^(423*k+T)) :
    Funds 2 N (R^(T)) (R^(423*k)) ((R:ℝ)^(423*k+1)) (slope k) := by
  have a := (slack_bounds kp).1
  refine ⟨by positivity,?_,?_⟩
  · intro d dp small
    rw [one_le_div (by positivity),← price_eq kp rp]
    exact rpow_le_rpow (by positivity) (Nat.cast_le.mpr small) (by unfold slope;linarith)
  intro d h
  have dp : 0 < d := by omega
  have u := cost_tail gap tp kp rp h
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    _ ≤ (R:ℝ)^(423*k+T)*(d:ℝ)^slope k :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast nx) (by positivity)
    _ = (R:ℝ)^(423*k+1)*((R:ℝ)^(T-1)*(d:ℝ)^slope k) := by
      rw [← mul_assoc,← pow_add,show 423*k+1+(T-1)=423*k+T by omega]
    _ ≤ (R:ℝ)^(423*k+1)*((d:ℝ)^(2-slope k)*(d:ℝ)^slope k) := by gcongr
    _ = _ := by rw [← Real.rpow_add (by positivity),sub_add_cancel,rpow_two]
theorem finite (s : Grid T (423*k) R) (pr : Primes P) (cap : H.card ≤ R)
    (meth : Method T (423*k) R) (lo : ∀ a ∈ H, a < b) (hi : b+N ≤ R^(423*k+T)+1)
    (nx : N ≤ R^(423*k+T)) (res : reserve (mask 1 H) P (slope k) ≤ R)
    (score : Bounded F 1) :
    |total 2 (mask 1 H) P b (range N) F - N*ideal 2 (mask 1 H) P F| ≤
      (R:ℝ)^(423*k+22) := by
  have rp := s.one
  have := s.gap
  have big := s.rp
  have a := approximate (funds s.gap s.tp (by have := s.gap;have := s.tp;omega : 1 ≤ k) rp nx) (Nat.pow_le_pow_right rp (by omega))
    score (mask_valid 1 H pr) b
  apply a.trans
  apply (add_le_add (mul_le_mul_of_nonneg_left res (by positivity))
    (excess s pr cap meth lo hi)).trans
  have g : (4:ℝ) ≤ R := by exact_mod_cast (le_trans (by decide : 4 ≤ 100) big)
  have w : 1 ≤ (R:ℝ) := by linarith
  have t := pow_le_pow_right₀ w (by omega : 423*k+1+1 ≤ 423*k+21)
  rw [pow_succ' (R:ℝ) (423*k+21),mul_assoc,← pow_succ]
  nlinarith [mul_le_mul_of_nonneg_right g (by positivity : (0:ℝ) ≤ (R:ℝ)^(423*k+21))]

end
end PairBound.Law.Far
