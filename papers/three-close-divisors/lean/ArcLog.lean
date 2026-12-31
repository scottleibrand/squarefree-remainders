import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Exact interval certificates for rational logarithms. Use the standard
atanh remainder theorem with a common integer denominator. -/
noncomputable section
open Real Finset
namespace AiryODE.Arc.Log

def oddProd : ℕ → ℕ
  | 0 => 1
  | n+1 => oddProd n * (2*n+1)

def numerator (a b : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => numerator a b n * (b^2*(2*n+1)) + a^(2*n+1)*b * oddProd n

def denominator (b n : ℕ) := oddProd n * b^(2*n)

variable {a b n l u c : ℕ}

theorem odd_pos (n : ℕ) : 0 < oddProd n := by
  induction n with
  | zero => simp [oddProd]
  | succ n ih => rw [oddProd];positivity

theorem den_pos (p : 0 < b) (n : ℕ) : 0 < denominator b n :=
  Nat.mul_pos (odd_pos _) (pow_pos p _)

theorem partial_eq (a : ℕ) (p : 0 < b) (n : ℕ) :
    (∑ i ∈ range n, ((a:ℝ)/b)^(2*i+1) / (2*(i:ℝ)+1)) =
    (numerator a b n:ℝ) / denominator b n := by
  induction n with
  | zero => simp [numerator]
  | succ n ih =>
    have hp : (0:ℝ) < b := Nat.cast_pos.mpr p
    have op : (0:ℝ) < oddProd n := Nat.cast_pos.mpr (odd_pos _)
    rw [sum_range_succ,ih,numerator,denominator,denominator,oddProd,
      show 2*(n+1)=2*n+2 by omega,pow_add b (2*n) 2,div_pow,pow_succ (b:ℝ) (2*n)]
    push_cast
    field_simp

def Check (a b n l u c : ℕ) : Prop :=
  0 < b ∧ 0 < c ∧ 2*a ≤ b ∧
  l * denominator b n ≤ 2 * numerator a b n * c ∧
  (2*numerator a b n*b + 4*a^(2*n+1)*oddProd n) * c ≤ u*(denominator b n*b)

instance : Decidable (Check a b n l u c) := by unfold Check;infer_instance

theorem rem (p : 0 < b) (e : 2*a ≤ b) (n : ℕ) :
    let x := (a:ℝ)/b
    let s := (numerator a b n:ℝ)/denominator b n
    2*s ≤ log ((1+x)/(1-x)) ∧ log ((1+x)/(1-x)) ≤ 2*s+4*x^(2*n+1) := by
  intro x s
  have hp : (0:ℝ) < b := Nat.cast_pos.mpr p
  have xp : 0 ≤ x := by unfold x; positivity
  have xs : x ≤ 1/2 := (div_le_iff₀ hp).mpr (by
    linarith only [show 2*(a:ℝ) ≤ b by exact_mod_cast e])
  have xt : x < 1 := by linarith
  have u := Real.sum_range_le_log_div xp xt n
  have v := Real.log_div_le_sum_range_add xp xt n
  have w : x^(2*n+1) / (1-x^2) ≤ 2*x^(2*n+1) := by
    have t : 1/2 ≤ 1-x^2 := by nlinarith
    rw [div_le_iff₀ (by linarith : 0 < 1-x^2)]
    linarith only [mul_le_mul_of_nonneg_right t (pow_nonneg xp (2*n+1))]
  change ∑ i ∈ range n, x^(2*i+1)/(2*(i:ℝ)+1) ≤ _ at u
  have eq : ∑ i ∈ range n, x^(2*i+1)/(2*(i:ℝ)+1) = s := partial_eq _ p _
  constructor <;> linarith only [u,v,w,eq]

theorem Check.enclose (h : Check a b n l u c) :
    (l:ℝ)/c ≤ log (((b:ℝ)+a)/(b-a)) ∧ log (((b:ℝ)+a)/(b-a)) ≤ (u:ℝ)/c := by
  obtain ⟨pb,pc,e,v,w⟩ := h
  have bp : (0:ℝ) < b := Nat.cast_pos.mpr pb
  have cp : (0:ℝ) < c := Nat.cast_pos.mpr pc
  have op : (0:ℝ) < oddProd n := Nat.cast_pos.mpr (odd_pos _)
  have dp : (0:ℝ) < denominator b n := Nat.cast_pos.mpr (den_pos pb _)
  have r := rem pb e n
  dsimp only at r
  rw [show (1+(a:ℝ)/b)/(1-(a:ℝ)/b)=((b:ℝ)+a)/(b-a) by
    rw [← div_self bp.ne',← add_div,← sub_div,div_div_div_cancel_right₀ bp.ne']] at r
  refine ⟨le_trans ?_ r.1,r.2.trans ?_⟩
  · rw [← mul_div_assoc,div_le_div_iff₀ cp dp]
    exact_mod_cast v
  have k : 2*((numerator a b n:ℝ)/denominator b n)+4*((a:ℝ)/b)^(2*n+1) =
      (2*(numerator a b n:ℝ)*b + 4*(a:ℝ)^(2*n+1)*oddProd n) / (denominator b n*b) := by
    unfold denominator
    rw [div_pow,pow_succ (b:ℝ) (2*n)]
    push_cast
    field_simp
  rw [k,div_le_div_iff₀ (mul_pos dp bp) cp]
  exact_mod_cast w

#print axioms Check.enclose
end AiryODE.Arc.Log
