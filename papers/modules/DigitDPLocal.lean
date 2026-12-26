import DigitDPQuery
import Mathlib.FieldTheory.Finite.Basic

/-! On a full binary layer, exchange gives equidistribution through
the middle. For either edge use the cardinality of the smaller side. -/
namespace DigitDP
open Finset BinaryLayer DigitDPStatement SwapCounts
open scoped Classical
noncomputable section
variable {h k M j H : ℕ} [NeZero M] {η : ℝ}

def mean (P : ZMod M → Prop) := ((univ.filter P).card:ℝ)/M

lemma range (P : ZMod M → Prop) : 0 ≤ mean P ∧ mean P ≤ 1 := by
  have p : 0 < (M:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne M)
  have h := card_filter_le univ P
  rw [card_univ,ZMod.card] at h
  exact ⟨div_nonneg (Nat.cast_nonneg _) p.le,(div_le_one p).mpr (by exact_mod_cast h)⟩

lemma average_shift (P : ZMod M → Prop) (x : ZMod M) :
    average (fun z => P (x-z)) = mean P := by
  rw [average,mean]
  congr 1
  have a : (∑ z : ZMod M, if P (x-z) then (1:ℝ) else 0) =
      ∑ z : ZMod M, if P z then (1:ℝ) else 0 :=
    Equiv.sum_comp (Equiv.subLeft x) (fun z => if P z then (1:ℝ) else 0)
  rw [a,← sum_filter,sum_const,nsmul_eq_mul,mul_one]

omit [NeZero M] in
lemma all_table (h k : ℕ) (x : ZMod M) :
    table (fun _ => True) h k x = h.choose k := by
  rw [tab,count,filter_true,layer_card]

omit [NeZero M] in
lemma table_le (P : ZMod M → Prop) (h k : ℕ) (x : ZMod M) :
    table P h k x ≤ h.choose k := by
  rw [tab,count,← layer_card]
  exact card_filter_le ..

def full_bound (M : ℕ) [NeZero M] (j : ℕ) (η : ℝ) :=
  ∀ h k : ℕ, j ≤ k → k+j ≤ h → ∀ P : ZMod M → Prop, ∀ x : ZMod M,
    |(table P h k x:ℝ)-mean P*(h.choose k:ℝ)| ≤ η*h.choose k

lemma modular (odd : Odd M) (ep : 0 < η) :
    ∃ j : ℕ, 0 < j ∧ full_bound M j η := by
  have tp := Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne M))
  have per := Nat.ModEq.pow_totient (Nat.coprime_two_left.mpr odd)
  obtain ⟨J,jp,c⟩ := BinaryLayer.modular tp per ep
  refine ⟨J,jp,?_⟩
  intro h k lo hi P x
  have b := c h k (2^(h+1)) lo hi (fun z => P (x-z))
  have e : viable h k (2^(h+1)) = layer h k :=
    filter_true_of_mem (fun _ m => small_value (layer_mem.mp m).1)
  rw [e,layer_card,average_shift,mul_comm _ (mean P)] at b
  rw [tab,count]
  exact b

lemma edge_size (hp : 0 < H) (le : h ≤ H) (sm : k < j ∨ h < k+j) :
    h.choose k ≤ H^j := by
  by_cases fit : k ≤ h
  · have small (l) (ll : l ≤ j) : h.choose l ≤ H^j := by
      exact (Nat.choose_le_pow h l).trans ((Nat.pow_le_pow_left le l).trans
        (Nat.pow_le_pow_right hp ll))
    rcases sm with a|b
    · exact small k a.le
    rw [← Nat.choose_symm fit]
    exact small _ (by omega)
  rw [Nat.choose_eq_zero_of_lt (by omega)]
  exact Nat.zero_le _

lemma per_table (hp : 0 < H) (le : h ≤ H) (ep : 0 < η) (ok : full_bound M j η)
    (P : ZMod M → Prop) (k : ℕ) (x : ZMod M) :
    |(table P h k x:ℝ) - mean P * (table (fun _ => True) h k x:ℝ)| ≤
      η * (table (fun _ => True) h k x:ℝ) + (H:ℝ)^j := by
  rw [all_table]
  by_cases mid : j ≤ k ∧ k+j ≤ h
  · exact (ok h k mid.1 mid.2 P x).trans (le_add_of_nonneg_right (by positivity))
  have z : (h.choose k:ℝ) ≤ (H:ℝ)^j := by
    exact_mod_cast edge_size hp le (show k < j ∨ h < k+j by omega)
  refine le_trans ?_ (le_add_of_nonneg_left (by positivity) : (H:ℝ)^j ≤
    η*(h.choose k:ℝ)+(H:ℝ)^j)
  have l := mul_nonneg (range P).1 (Nat.cast_nonneg (α:=ℝ) (h.choose k))
  have u := mul_le_of_le_one_left (Nat.cast_nonneg (α:=ℝ) (h.choose k)) (range P).2
  have a := Nat.cast_le (α:=ℝ) |>.mpr (table_le P h k x)
  rw [abs_le]
  constructor <;> linarith only [z,l,u,a,Nat.cast_nonneg (α:=ℝ) (table P h k x)]

#print axioms per_table
end
end DigitDP
