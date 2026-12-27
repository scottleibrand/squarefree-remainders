import DefectTilt

namespace Defect
open Finset Real Filter
open scoped Classical
noncomputable section
variable {B R n m p : ℕ} {J U S P : Finset ℕ} {Z Y σ ε : ℝ}
variable {X η : ℝ}

lemma convert_cost (xp : 1 ≤ X) (rl : 0 < R) (ru : (R:ℝ) ≤ X)
    (ep : 0 < η) (eu : η ≤ 1/2) (h : Y ≤ η*log X) :
    (X^η*√R)^(1+η) * exp Y ≤ √R * X^(3*η) := by
  have x := zero_lt_one.trans_le xp
  have nn : 0 ≤ log X := log_nonneg xp
  have low : (0:ℝ) < R := Nat.cast_pos.mpr rl
  have e := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left eu ep.le) nn
  rw [←log_le_log_iff (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_exp,log_rpow (by positivity),log_mul (by positivity) (by positivity),
    log_rpow x,log_mul (by positivity) (by positivity),log_rpow x]
  have fine : log (√(R:ℝ)) ≤ log X/2 := by
    rw [log_sqrt low.le];linarith [log_le_log low ru]
  linarith only [h,e,mul_le_mul_of_nonneg_left fine ep.le]

lemma local_count (ep : 0 < η) (eu : η ≤ 1/2) {C : ℝ} (cp : 0 < C) :
    ∃ K : ℕ, ∀ (X : ℝ) (P S : Finset ℕ) (B R : ℕ), 1 ≤ X → 0 < R → (R:ℝ) ≤ X →
      (S.card:ℝ) ≤ C*log X →
      (∀ p ∈ P, K < p ∧ p.Prime ∧ (p:ℝ) ≤ X^η) →
      ((winners P S B R).card:ℝ) ≤ √R * X^(3*η) := by
  obtain ⟨K,k⟩ := tail (by linarith : 1 < 1+η) (by positivity : 0 < η/C)
  refine ⟨K,?_⟩
  intro X P S B R xp rl ru count good
  apply (allocation rl (one_le_rpow xp ep.le) (fun p hp => (good p hp).2) S B
    (by positivity : 0 ≤ 1+η)).trans
  apply convert_cost xp rl ru ep eu
  have l := mul_le_mul count (k P fun p hp => (good p hp).1)
    (sum_nonneg fun _ _ => by unfold w;positivity) (mul_nonneg cp.le (log_nonneg xp))
  exact l.trans_eq (by field_simp)

#print axioms local_count
end
end Defect
