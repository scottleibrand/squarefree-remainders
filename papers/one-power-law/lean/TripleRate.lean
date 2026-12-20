import TripleQuota

/-! The uniform 423/709 + ε exceptional-set exponent for families
with a fixed positive margin. -/
namespace ShiftGap.Rankin.Three
open Finset Branch PairBound Filter Real
open scoped Classical
noncomputable section

variable {v : Shifts} {L R n k j l X : ℕ} {δ ε γ α : ℝ} {G : Family} {A F : Finset ℕ}
  {P₀ : ℕ → Prop}

lemma extend {D : ℝ} (dp : 0 < D) (good : ∀ᶠ j in atTop, Valid k j D P₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ j, Valid k j C P₀ := by
  obtain ⟨J,hJ⟩ := eventually_atTop.mp good
  let C := D + (((2:ℝ)^J)^(709*k)+1)
  have cp : 0 < C := by unfold C; positivity
  refine ⟨C,cp,?_⟩
  intro j A size prop
  rcases le_total J j with t|t
  · exact (hJ j t A size prop).trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (by positivity)) (by positivity))
  have sub : A ⊆ range ((2^J)^(709*k)+1) := fun n h =>
    mem_range.mpr (Nat.lt_succ_of_le ((size n h).trans
      (Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide) t) _)))
  have card := card_le_card sub
  rw [card_range] at card
  apply le_trans (b:=C) _ (le_mul_of_one_le_right cp.le (one_le_pow₀ (one_le_pow₀ (by norm_num))))
  exact le_trans (by exact_mod_cast card : (A.card:ℝ) ≤ ((2:ℝ)^J)^(709*k)+1)
    (le_add_of_nonneg_left dp.le)

lemma promote {D : ℝ} (kp : 1 ≤ k) (dp : 0 < D)
    (good : ∀ᶠ j in atTop, Valid k j D P₀) (ap : 0 ≤ α)
    (rate : ((423*k+37:ℕ):ℝ) ≤ ((709*k:ℕ):ℝ)*α) : globalCount P₀ α := by
  obtain ⟨C,cp,hC⟩ := extend dp good
  refine ⟨C*2^(423*k+37),by positivity,?_⟩
  intro X xp S up prop
  let B := (2:ℕ)^(709*k)
  let j := Nat.log B X
  have bp : 1 < B := Nat.one_lt_pow (by omega) (by decide)
  have t (m : ℕ) : B^m = (2^m)^(709*k) := by
    unfold B
    rw [← pow_mul,← pow_mul,mul_comm]
  have ub : X ≤ (2^(j+1))^(709*k) := by
    rw [← t]
    exact (Nat.lt_pow_succ_log_self bp _).le
  have lb : ((2:ℝ)^j)^(709*k) ≤ X := by
    exact_mod_cast (t j).symm.trans_le (Nat.pow_log_le_self _ xp.ne')
  have base : 1 ≤ (2:ℝ)^j := one_le_pow₀ (by norm_num)
  have e : ((2:ℝ)^j)^(423*k+37) ≤ (X:ℝ)^α := by
    apply le_trans _ (rpow_le_rpow (by positivity) lb ap)
    have r := rpow_le_rpow_of_exponent_le base rate
    rwa [rpow_natCast,rpow_natCast_mul (by positivity)] at r
  apply (hC (j+1) S (fun n h => (up n h).trans ub) prop).trans
  rw [pow_succ' (2:ℝ) j,mul_pow,← mul_assoc]
  exact mul_le_mul_of_nonneg_left e (by positivity)

theorem margin_count (he : 0 < ε) (gp : 0 < γ) (ok : margin G P₀ γ) :
    ∃ η : ℝ, 0 < η ∧ globalCount (fun n => P₀ n ∧
      ((passes G (length n) n).card:ℝ) ≤ (length n:ℝ)*η) (423/709+ε) := by
  obtain ⟨k,hk⟩ := exists_nat_gt (1+1/ε)
  have le : (1:ℝ) < k := lt_trans (lt_add_of_pos_right _ (by positivity)) hk
  have kp : 1 < k := by exact_mod_cast le
  have hi := (div_lt_iff₀ he).mp (by linarith : 1/ε < k)
  obtain ⟨D,dp,bd⟩ := bound kp.le gp ok
  refine ⟨quota (210*k) γ,by unfold quota;positivity,?_⟩
  apply promote (by omega : 1 ≤ 210*k) dp bd (by positivity)
  push_cast
  linarith

end
end ShiftGap.Rankin.Three
