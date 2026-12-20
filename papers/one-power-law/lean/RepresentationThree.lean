import RepresentationStep
import RepresentationBiasQuestion

namespace Representation
open Finset Real Filter Spread Spread.Binary ShiftGap ShiftGap.Rankin ShiftGap.Orders PairBound
open scoped Classical
noncomputable section
variable {q r m k j B D L n a b R T X : ℕ} {δ η ε C : ℝ} {S : Finset ℕ} {w : List ℕ}

/-! The first odd prime leaves an exactly calculable bias. -/

lemma small_base (n : ℕ) :
    model 3 6 0 n = if n%9 = 0 then 0 else 1 := by
  have eq : safe 3 n [] ↔ n%9 ≠ 0 := by
    constructor
    · intro h e
      apply h 3 Nat.prime_three (by decide) le_rfl
      simpa [Nat.ModEq] using e.symm
    intro h p _ o l
    have : p = 3 := by omega
    subst p
    simpa [Nat.ModEq] using Ne.symm h
  rw [model_eq,total,tuples,sum_singleton,eq]
  by_cases h : n%9 = 0 <;> simp [flag,h]

lemma small_first (n : ℕ) : model 3 6 1 n = relative 1 n * expected 3 := by
  have eq : model 3 6 1 n = model 3 6 1 (n%9) := by
    apply periodic
    rw [mod_nine]
    exact (Nat.mod_modEq ..).symm
  rw [eq,step_three,mean_three,relative,← Nat.mod_mod_of_dvd n (by decide : 3 ∣ 9)]
  have h := Nat.mod_lt n (by decide : 0 < 9)
  generalize n%9 = b at h ⊢
  interval_cases b <;> norm_num [small_base]

lemma relative_step (k n : ℕ) : relative (k+1) n =
    (relative k (n+7) + relative k (n+5) + relative k (n+1) +
     relative k (n+2) + relative k (n+4) + relative k (n+8))/6 := by
  unfold relative
  simp only [Nat.add_mod n, pow_succ]
  have h := Nat.mod_lt n (by decide : 0 < 3)
  generalize n%3 = b at h ⊢
  interval_cases b <;> norm_num <;> ring

theorem three (kp : 0 < k) (n : ℕ) : model 3 6 k n = relative k n * expected 3 := by
  induction k, kp using Nat.le_induction generalizing n with
  | base => exact small_first n
  | succ k _ ih =>
    rw [step_three,relative_step]
    simp only [ih]
    ring

end
end Representation
