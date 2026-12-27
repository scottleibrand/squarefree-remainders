import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace Protected
open Real
noncomputable section

/-- The slopes of chords through (1,0) of the log graph decrease. -/
lemma log_chord {x y : ℝ} (hx : 1 ≤ x) (h : x ≤ y) :
    (x-1)*log y ≤ (y-1)*log x := by
  have px : 0 < x := by linarith
  have py := px.trans_le h
  have a := log_le_sub_one_of_pos (div_pos py px)
  rw [log_div py.ne' px.ne', div_sub_one px.ne'] at a
  have g := log_le_sub_one_of_pos (inv_pos.mpr px)
  rw [log_inv] at g
  have b : (x-1)/x ≤ log x := by
    rw [sub_div,div_self px.ne',one_div]
    linarith
  have z := mul_le_mul_of_nonneg_left a (sub_nonneg.mpr hx)
  have t := mul_le_mul_of_nonneg_left b (sub_nonneg.mpr h)
  rw [show (x-1)*((y-x)/x) = (y-x)*((x-1)/x) by ring] at z
  linarith

/-- Charge a for the ordinary endpoint and b for full forcing. -/
lemma endpoint {p x a b c : ℝ} (hp : 1 < p) (h : 0 ≤ x) (h' : x ≤ p-1)
    (left : a - log p ≤ c) (right : a - b*(p-1) ≤ c) :
    a - log (p-x) - b*x ≤ c := by
  have e := log_chord (show 1 ≤ p-x by linarith) (by linarith : p-x ≤ p)
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hp)
  linarith [mul_le_mul_of_nonneg_left left (show 0 ≤ p-x-1 by linarith),
    mul_le_mul_of_nonneg_left right h]

structure Budget (b : ℝ) : Prop where
  lb : log 3 / 2 < b
  ub : b ≤ log 2

theorem available : ∃ b, Budget b ∧ b < log 2 := by
  have lt : log 3 / 2 < log 2 := by
    have h := log_lt_log (by norm_num) (by norm_num : (3:ℝ) < 2^2)
    rw [log_pow] at h
    norm_num at h
    linarith
  obtain ⟨b,h,h'⟩ := exists_between lt
  exact ⟨b,⟨h,h'.le⟩,h'⟩

lemma Budget.pos {b : ℝ} (h : Budget b) : 0 < b :=
  lt_trans (half_pos (log_pos (by norm_num : (1:ℝ) < 3))) h.lb

def price (b : ℝ) (p : ℕ) : ℝ := if p = 2 then log 2 else b

lemma Budget.cost_pos {b : ℝ} (h : Budget b) (p : ℕ) : 0 < price b p := by
  unfold price
  split
  · exact log_pos (by norm_num)
  · exact h.pos

lemma Budget.cost_le {b : ℝ} (h : Budget b) (p : ℕ) : price b p ≤ log 2 := by
  unfold price
  split
  · exact le_rfl
  · exact h.ub

def rate (b s : ℝ) (p : ℕ) :=
  max (exp (s*log p-log p)) (exp (s*(log p-b*(p-1:ℝ))))

lemma rate_pos (b s : ℝ) (p : ℕ) : 0 < rate b s p :=
  lt_of_lt_of_le (exp_pos _) (le_max_left ..)

lemma log_gap {p : ℕ} (hp : 3 ≤ p) (b : ℝ) :
    log p - b*(p-1:ℝ) ≤ -(b-log 3/2)*(p-1:ℝ) := by
  have h := log_chord (by norm_num : (1:ℝ) ≤ 3) (show (3:ℝ) ≤ p by exact_mod_cast hp)
  linarith

theorem rate_lt {p : ℕ} {b s : ℝ} (hb : Budget b) (hp : 3 ≤ p)
    (hs : 0 < s) (hs' : s < 1) : rate b s p < 1 := by
  have pp : 1 < (p:ℝ) := by exact_mod_cast (show 1 < p by omega)
  apply max_lt
  · rw [exp_lt_one_iff]
    nlinarith [log_pos pp]
  rw [exp_lt_one_iff]
  exact mul_neg_of_pos_of_neg hs ((log_gap hp b).trans_lt
    (mul_neg_of_neg_of_pos (neg_neg_of_pos (sub_pos.mpr hb.lb)) (sub_pos.mpr pp)))

theorem one_digit {p t : ℕ} (hp : 1 < p) (ht : t < p) (b s : ℝ) :
    exp (s*log p) * ((p-t:ℕ):ℝ)⁻¹ * exp (-s*b*t) ≤ rate b s p := by
  have pg : 1 < (p:ℝ) := by exact_mod_cast hp
  have ht' : (t:ℝ) < p := by exact_mod_cast ht
  have le : (t:ℝ) ≤ p-1 := by
    rw [le_sub_iff_add_le]
    exact_mod_cast (show t+1 ≤ p from ht)
  rw [Nat.cast_sub ht.le,← exp_log (sub_pos.mpr ht'),← exp_neg,←exp_add,←exp_add]
  rw [show s*log p + -log ((p:ℝ)-t) + -s*b*t = s*log p - log ((p:ℝ)-t) - s*b*t by ring]
  have h := endpoint (x := t) (a := s*log p) (b := s*b) pg (by positivity) le
    (le_max_left _ (s*(log p - b*(p-1:ℝ)))) (by
      rw [show s*log p - s*b*(p-1:ℝ) = s*(log p-b*(p-1:ℝ)) by ring]
      exact le_max_right _ _)
  unfold rate
  simpa only [le_max_iff, exp_le_exp] using h

#print axioms one_digit
#print axioms rate_lt
end
end Protected
