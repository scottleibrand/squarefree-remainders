import SurvivePowers
import Mathlib.NumberTheory.Primorial

/-! Elementary uniform lower bound for the ordinary product. Central binomial
coefficients give a loss of at most 2/j in (2^j, 2^(j+1)]. -/
namespace ShiftGap.Envelope
open Finset Real
noncomputable section
variable {s : Finset ℕ} {j : ℕ}

def factor (q : ℕ) : ℝ := ((q-1:ℕ):ℝ)/q

lemma layer_size (hs : Good s) (lo : ∀ q ∈ s, 2^j < q) (hi : ∀ q ∈ s, q ≤ 2^(j+1)) :
    j*s.card ≤ 2^j+2^j := by
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < (2:ℕ))).mp
  calc
    _ = ∏ _q ∈ s, (2:ℕ)^j := by rw [prod_const,pow_mul]
    _ ≤ ∏ q ∈ s, q := prod_le_prod₀ (fun _ _ => Nat.zero_le _) (fun q hq => (lo q hq).le)
    _ ≤ (2^j+2^j).choose (2^j) := by
      apply Nat.le_of_dvd (Nat.choose_pos (Nat.le_add_right ..))
      apply prod_primes_dvd _ (fun q hq => (hs q hq).1.prime)
      intro q hq
      exact (hs q hq).1.dvd_choose_add (lo q hq) (lo q hq)
        (by simpa [pow_succ,mul_two] using hi q hq)
    _ ≤ _ := Nat.choose_le_two_pow ..

lemma factor_ge {q : ℕ} (h : 0 < q) : factor q = 1-1/q := by
  have pos : (0:ℝ) < q := by exact_mod_cast h
  rw [factor,Nat.cast_sub h,Nat.cast_one,sub_div,div_self pos.ne']

lemma product_linear (hs : Good s) (lo : ∀ q ∈ s, 2^j < q) :
    1 - (s.card:ℝ)/2^j ≤ ∏ q ∈ s, factor q := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert q s ne ih =>
    have mem : q ∈ insert q s := mem_insert_self ..
    have qp := (hs q mem).1.pos
    have h := ih (fun i hi => hs i (mem_insert_of_mem hi))
      (fun i hi => lo i (mem_insert_of_mem hi))
    have a : 1 / (q:ℝ) ≤ 1 / 2^j :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (lo q mem).le)
    have b := mul_le_mul_of_nonneg_left h (show 0 ≤ factor q by unfold factor;positivity)
    rw [factor_ge qp] at b
    rw [prod_insert ne,card_insert_of_notMem ne,Nat.cast_add,Nat.cast_one,factor_ge qp,add_div]
    apply le_trans _ b
    nlinarith only [a,show (0:ℝ) ≤ (1/q)*((s.card:ℝ)/2^j) by positivity]

lemma product_layer (l : 3 ≤ j) (hs : Good s) (lo : ∀ q ∈ s, 2^j < q)
    (hi : ∀ q ∈ s, q ≤ 2^(j+1)) :
    ((j:ℝ)-2)/j ≤ ∏ q ∈ s, factor q := by
  have jp : 0 < (j:ℝ) := by have : 0 < j := by omega
                            positivity
  have z : (s.card:ℝ)/2^j ≤ 2/j := by
    rw [div_le_div_iff₀ (by positivity) jp,mul_comm,two_mul]
    exact_mod_cast layer_size hs lo hi
  apply le_trans _ (product_linear hs lo)
  rw [sub_div,div_self jp.ne']
  linarith

def low (j : ℕ) : ℝ := 1/(128*((j:ℝ)-2)*(j-1))

lemma low_pos (l : 3 ≤ j) : 0 < low j := by
  have a : (3:ℝ) ≤ j := by exact_mod_cast l
  unfold low
  exact one_div_pos.mpr (mul_pos (mul_pos (by norm_num) (by linarith)) (by linarith))

lemma product_min (hs : Good s) (hi : ∀ q ∈ s, q ≤ 2^3) :
    low 3 ≤ ∏ q ∈ s, factor q := by
  have inc : s ⊆ Ioc 0 8 := fun q hq => mem_Ioc.mpr ⟨(hs q hq).1.pos,hi q hq⟩
  have size : s.card ≤ 8 := by simpa using card_le_card inc
  calc
    _ = (1/2:ℝ)^8 := by norm_num [low]
    _ ≤ (1/2:ℝ)^s.card := pow_le_pow_of_le_one (by norm_num) (by norm_num) size
    _ = ∏ _q ∈ s, (1/2:ℝ) := by rw [prod_const]
    _ ≤ _ := by
      apply prod_le_prod₀ (fun _ _ => by norm_num)
      intro q hq
      rw [factor_ge (hs q hq).1.pos]
      have b := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 2)
        (by exact_mod_cast (hs q hq).1.two_le : (2:ℝ) ≤ q)
      linarith

theorem product_low (l : 3 ≤ j) (hs : Good s) (hi : ∀ q ∈ s, q ≤ 2^j) :
    low j ≤ ∏ q ∈ s, factor q := by
  induction j, l using Nat.le_induction generalizing s with
  | base => exact product_min hs hi
  | succ j l ih =>
    have h : (3:ℝ) ≤ j := by exact_mod_cast l
    have jp : 0 < (j:ℝ) := by linarith
    have a : 0 < (j:ℝ)-2 := by linarith
    have b : 0 < (j:ℝ)-1 := by linarith
    have step : low (j+1) = low j * (((j:ℝ)-2)/j) := by
      unfold low
      rw [Nat.cast_add,Nat.cast_one,show (j:ℝ)+1-2=j-1 by ring,add_sub_cancel_right]
      field_simp
    rw [step,← prod_filter_mul_prod_filter_not s (fun q => q ≤ 2^j)]
    exact mul_le_mul (ih (fun q hq => hs q (mem_filter.mp hq).1)
      (fun q hq => (mem_filter.mp hq).2))
      (product_layer l (fun q hq => hs q (mem_filter.mp hq).1)
        (fun q hq => Nat.lt_of_not_ge (mem_filter.mp hq).2) (fun q hq => hi q (mem_filter.mp hq).1))
      (div_nonneg a.le jp.le) (prod_nonneg fun _ _ => by unfold factor;positivity)

end
end ShiftGap.Envelope
