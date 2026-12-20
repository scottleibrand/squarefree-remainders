import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Harmonic averaging of losses at multiples of distinct prime squares. -/
namespace RunSpacing
open Finset Real
noncomputable section

variable {P : Finset ℕ} {H p : ℕ} {w : ℝ}

def bad (P : Finset ℕ) (h : ℕ) := (P.filter fun q => q^2 ∣ h).card

def weight (P : Finset ℕ) (w : ℝ) (h : ℕ) := w ^ bad P h / (h : ℝ)

lemma cancel_bad (hp : p.Prime) (out : p ∉ P) (pr : ∀ q ∈ P, Nat.Prime q)
    (k : ℕ) : bad P (p^2*k) = bad P k := by
  unfold bad
  congr 1
  apply filter_congr
  intro q hq
  have neq : q ≠ p := by rintro rfl; exact out hq
  have co := (Nat.coprime_primes (pr q hq) hp).mpr neq
  exact ((co.pow_left 2).pow_right 2).dvd_mul_left

lemma multiples (hp : p.Prime) (out : p ∉ P) (pr : ∀ q ∈ P, Nat.Prime q)
    (hw : 1 ≤ w) (H : ℕ) :
    ∑ h ∈ (Icc 1 H).filter (fun h => p^2 ∣ h), weight P w h ≤
      (∑ h ∈ Icc 1 H, weight P w h) / (p:ℝ)^2 := by
  rw [Finset.sum_div]
  have pos : 0 < p^2 := pow_pos hp.pos _
  refine sum_le_sum_of_injOn (fun h => h / p^2) ?_ ?_ ?_ ?_
  · intro i hi j hj eq
    have di := (mem_filter.mp hi).2
    have dj := (mem_filter.mp hj).2
    exact (Nat.mul_div_cancel' di).symm.trans
      ((congrArg (fun k => p^2*k) eq).trans (Nat.mul_div_cancel' dj))
  · intro i hi
    obtain ⟨h,hh,rfl⟩ := mem_image.mp hi
    obtain ⟨r,d⟩ := mem_filter.mp hh
    obtain ⟨l,u⟩ := mem_Icc.mp r
    exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd l d) pos, (Nat.div_le_self _ _).trans u⟩
  · intro h hh
    obtain ⟨k,rfl⟩ := (mem_filter.mp hh).2
    simp only [weight, cancel_bad hp out pr, Nat.mul_div_cancel_left _ pos,
      Nat.cast_mul, Nat.cast_pow]
    exact le_of_eq (by ring)
  · intro h _ _
    have : 0 ≤ w := by linarith
    unfold weight
    positivity

lemma step_weight (out : p ∉ P) (h : ℕ) (w : ℝ) :
    weight (insert p P) w h = weight P w h +
      (w-1) * (if p^2 ∣ h then weight P w h else 0) := by
  unfold weight bad
  rw [filter_insert]
  split_ifs
  · rw [card_insert_of_notMem
      (show p ∉ P.filter (fun q => q^2 ∣ h) from fun e => out (mem_filter.mp e).1), pow_succ]
    ring
  · ring

theorem harmonic_product (pr : ∀ p ∈ P, Nat.Prime p) (hw : 1 ≤ w) (H : ℕ) :
    ∑ h ∈ Icc 1 H, weight P w h ≤
      (1 + log H) * ∏ p ∈ P, (1 + (w-1)/(p:ℝ)^2) := by
  induction P using Finset.induction_on with
  | empty =>
    have a := harmonic_le_one_add_log H
    rw [harmonic_eq_sum_Icc] at a
    push_cast at a
    simpa [weight, bad] using a
  | @insert p P out ih =>
    have hp := pr p (mem_insert_self ..)
    have rest : ∀ q ∈ P, Nat.Prime q := fun q h => pr q (mem_insert_of_mem h)
    have nn := sub_nonneg.mpr hw
    simp_rw [step_weight out]
    rw [sum_add_distrib, ← mul_sum, ← sum_filter, prod_insert out]
    apply (add_le_add le_rfl (mul_le_mul_of_nonneg_left (multiples hp out rest hw H) nn)).trans
    have e := mul_le_mul_of_nonneg_right (ih rest)
      (show (0:ℝ) ≤ 1 + (w-1)/(p:ℝ)^2 by positivity)
    convert e using 1 <;> ring

lemma product_exp {L : ℝ} (hw : 1 ≤ w) (hl : 0 < L)
    (big : ∀ p ∈ P, L ≤ (p:ℝ)) :
    ∏ p ∈ P, (1 + (w-1)/(p:ℝ)^2) ≤ exp (P.card * (w / L^2)) := by
  induction P using Finset.induction_on with
  | empty => simp
  | @insert p P out ih =>
    have nn := sub_nonneg.mpr hw
    have b := big p (mem_insert_self ..)
    have u : (w-1)/(p:ℝ)^2 ≤ w/L^2 :=
      div_le_div₀ (by linarith) (by linarith) (by positivity)
        (pow_le_pow_left₀ hl.le b 2)
    have factor : 1 + (w-1)/(p:ℝ)^2 ≤ exp (w/L^2) := by
      linarith [add_one_le_exp (w/L^2)]
    rw [prod_insert out, card_insert_of_notMem out, Nat.cast_add, Nat.cast_one,
      add_mul _ _ (w / L^2), one_mul, exp_add, mul_comm (exp _)]
    exact mul_le_mul factor (ih fun q h => big q (mem_insert_of_mem h))
      (prod_nonneg fun _ _ => by positivity) (exp_pos _).le

/-- A pointwise loss for each prime square dividing a frequency costs little
after weighting the frequencies by the reciprocal of their index. -/
theorem averaged {L C : ℝ} (pr : ∀ p ∈ P, Nat.Prime p)
    (hw : 1 ≤ w) (hl : 0 < L) (big : ∀ p ∈ P, L ≤ (p:ℝ)) (hc : 0 ≤ C)
    (f : ℕ → ℝ) (bound : ∀ h ∈ Icc 1 H, f h ≤ C * w ^ bad P h) :
    ∑ h ∈ Icc 1 H, f h / (h:ℝ) ≤
      C * ((1 + log H) * exp (P.card * (w / L^2))) := by
  apply le_trans _ (mul_le_mul_of_nonneg_left ((harmonic_product pr hw H).trans
    (mul_le_mul_of_nonneg_left (product_exp hw hl big)
      (add_nonneg zero_le_one (log_natCast_nonneg H)))) hc)
  rw [mul_sum]
  apply sum_le_sum
  intro h hh
  rw [weight, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (bound h hh) (Nat.cast_nonneg h)

#print axioms harmonic_product
#print axioms averaged
end
end RunSpacing
