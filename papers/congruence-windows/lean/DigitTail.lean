import DigitSpread

namespace DigitCost
open Finset
noncomputable section
variable {I A B : Type} [DecidableEq I] {U D : Finset I} {k : ℕ}

def high (U : Finset I) (k : ℕ) := U.powerset.filter (fun s => k < s.card)

lemma half (big : 2*k < D.card) :
    (2:ℝ)^D.card ≤ 2*(high D k).card := by
  let low := D.powerset \ high D k
  have inj : low.card ≤ (high D k).card := by
    refine card_le_card_of_injOn (fun S => D \ S) ?_ ?_
    · intro S hS
      obtain ⟨m,n⟩ := mem_sdiff.mp hS
      have le := le_of_not_gt fun a => n (mem_filter.mpr ⟨m,a⟩)
      exact mem_filter.mpr ⟨mem_powerset.mpr sdiff_subset,
        by dsimp; rw [card_sdiff_of_subset (mem_powerset.mp m)]; omega⟩
    · intro S hS R hR eq
      dsimp at eq
      have a := mem_powerset.mp (mem_sdiff.mp hS).1
      have b := mem_powerset.mp (mem_sdiff.mp hR).1
      rw [← Finset.sdiff_sdiff_eq_self a,eq,Finset.sdiff_sdiff_eq_self b]
  have h : D.powerset.card ≤ 2*(high D k).card := by
    have z := card_le_card_sdiff_add_card (s:=D.powerset) (t:=high D k)
    unfold low at inj
    omega
  rw [card_powerset] at h
  exact_mod_cast h

lemma charge (sub : D ⊆ U) (big : 2*k < D.card) :
    (1:ℝ) ≤ 2 * ∑ R ∈ high U k, if R ⊆ D then 1/(2:ℝ)^D.card else 0 := by
  have eq : (high U k).filter (fun s => s ⊆ D) = high D k := by
    ext s
    simp only [high,mem_filter,mem_powerset]
    exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨h.1.trans sub,h.2⟩,h.1⟩⟩
  rw [← sum_filter,eq,sum_const,nsmul_eq_mul,← mul_assoc,mul_one_div]
  exact (one_le_div (by positivity)).mpr (half big)

/-- A tail bound for each Boolean table gives a tail bound for the
underlying nonnegative masses. No independence of the periods is needed. -/
theorem transfer (T : Finset A) (v : A → ℝ) (f : A → Finset I → ℝ)
    (Q : Finset B) (e : B → ℝ) (bits : B → Finset I)
    (sub : ∀ b ∈ Q, bits b ⊆ U)
    (cov : ∀ x y, ∑ a ∈ T, v a * f a x * f a y =
      ∑ b ∈ Q, e b * same (bits b) x y)
    (weights : ∀ a ∈ T, 0 ≤ v a) (total : ∑ a ∈ T, v a = 1)
    (mass : ∀ b ∈ Q, 0 ≤ e b) {δ : ℝ}
    (tail : ∀ a ∈ T, ∑ R ∈ high U k, (coeff U R (f a))^2 ≤ δ) :
    ∑ b ∈ Q with 2*k < (bits b).card, e b ≤ 2 * δ := by
  have z := sum_congr (s₂:=high U k) (s₁:=high U k) rfl fun R hR =>
    spread (mem_powerset.mp (mem_filter.mp hR).1) T v f Q e bits sub cov
  rw [sum_comm,sum_comm (s:=high U k)] at z
  have freq : (∑ a ∈ T, ∑ R ∈ high U k, v a * (coeff U R (f a))^2) ≤ δ := by
    conv_rhs => rw [← one_mul δ,← total,sum_mul]
    refine sum_le_sum fun a ha => ?_
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (tail a ha) (weights a ha)
  rw [z] at freq
  refine le_trans ?_ (mul_le_mul_of_nonneg_left freq (by norm_num : (0:ℝ) ≤ 2))
  rw [sum_filter,mul_sum]
  refine sum_le_sum fun b hb => ?_
  have pos := mass b hb
  rw [← mul_sum,mul_left_comm]
  split
  next big => exact le_mul_of_one_le_right pos (charge (sub b hb) big)
  next =>
    apply mul_nonneg pos
    apply mul_nonneg (by norm_num)
    exact sum_nonneg fun _ _ => by split <;> positivity

#print axioms transfer
end
end DigitCost
