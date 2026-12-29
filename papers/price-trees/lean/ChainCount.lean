import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith

/-! A binary choice in each of m disjoint buffers costs an exponential
number of distinguishable sample records. A chain of cuts of a linear
number of sites has only polynomially many records at fixed resolution. -/

namespace Ties
open Filter Finset

theorem enough_bits (J K : ℕ) :
    ∀ᶠ m : ℕ in atTop, (m*J + 1)^K < 2^m := by
  have h := isLittleO_pow_const_const_pow_of_one_lt (R := ℝ) K
    (show (1:ℝ) < 2 by norm_num)
  have hp : 0 < ((J:ℝ)+1)^K := by positivity
  filter_upwards [h.def (show (0:ℝ) < 1 / (2*((J:ℝ)+1)^K) by positivity),
    eventually_ge_atTop 1] with m hm h₁
  simp only [Real.norm_eq_abs,abs_of_nonneg (by positivity : (0:ℝ) ≤ (m:ℝ)^K),
    abs_of_nonneg (by positivity : (0:ℝ) ≤ 2^m)] at hm
  rw [one_div, inv_mul_eq_div, le_div_iff₀ (by positivity)] at hm
  have h₂ : (1:ℝ) ≤ m := by exact_mod_cast h₁
  have hr : ((m:ℝ) * J + 1)^K < 2^m := by
    calc
      _ ≤ ((m:ℝ)*(J+1))^K := pow_le_pow_left₀ (by positivity) (by linarith) K
      _ < _ := by
        rw [mul_pow]
        linarith [show (0:ℝ)<2^m by positivity]
  exact_mod_cast hr

abbrev Choice (m : ℕ) := Fin m → Bool

variable {X : Type} {m K N : ℕ}

def Cross (a b : Finset X) : Prop := ¬a ⊆ b ∧ ¬b ⊆ a

/-- The same chain has to accommodate the samples for every word.
All that is required of the readout is injectivity of complete records. -/
theorem crossing (cut : Choice m → Fin K → Finset X)
    (small : ∀ a k, #(cut a k) ≤ N)
    (readout : Function.Injective cut) (big : (N+1)^K < 2^m) :
    ∃ a b k l, Cross (cut a k) (cut b l) := by
  by_contra! h
  let code : Choice m → Fin K → Fin (N+1) := fun a k =>
    ⟨#(cut a k), Nat.lt_succ_of_le (small a k)⟩
  have inj : Function.Injective code := by
    intro a b e
    apply readout
    funext k
    have ce : #(cut a k) = #(cut b k) := congrArg Fin.val (congrFun e k)
    by_cases hab : cut a k ⊆ cut b k
    · exact eq_of_subset_of_card_le hab ce.ge
    · have hba : cut b k ⊆ cut a k := by
        by_contra hh
        exact h a b k k ⟨hab,hh⟩
      exact (eq_of_subset_of_card_le hba ce.le).symm
  have hc := Fintype.card_le_of_injective code inj
  simp only [Choice, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool] at hc
  exact big.not_ge hc

#print axioms enough_bits
#print axioms crossing
end Ties
