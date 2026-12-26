import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Label x by the unique f with x ≡ fq mod l. The start is
⌈fq/l⌉+d, computed using natural division. -/
namespace PairEnergy
open Finset
open scoped Classical
noncomputable section
variable {q Q Z l f d x y l' f' d' : ℕ}

def tag (q l x : ℕ) : ℕ :=
  if h : q.Coprime l ∧ 1 < l then
    (Nat.exists_mul_mod_eq_of_coprime x h.1 (Nat.ne_of_gt (Nat.zero_lt_one.trans h.2))).choose
  else 0

def start (q l f d : ℕ) := (f*q + l - 1)/l + d

def embed (q l f d x : ℕ) := (x + l*start q l f d - f*q)/l

lemma tag_lt (pr : 1 < l) (co : q.Coprime l) (x : ℕ) : tag q l x < l := by
  rw [tag,dite_eq_left (And.intro co pr)]
  exact (Nat.exists_mul_mod_eq_of_coprime x co (Nat.ne_of_gt (Nat.zero_lt_one.trans pr))).choose_spec.1

lemma tag_mod (pr : 1 < l) (co : q.Coprime l) (x : ℕ) :
    x ≡ tag q l x * q [MOD l] := by
  rw [tag,dite_eq_left (And.intro co pr),mul_comm]
  exact (Nat.exists_mul_mod_eq_of_coprime x co (Nat.ne_of_gt (Nat.zero_lt_one.trans pr))).choose_spec.2.symm

lemma tag_iff (pr : 1 < l) (co : q.Coprime l) (fl : f < l) :
    tag q l x = f ↔ x ≡ f*q [MOD l] := by
  constructor
  · rintro rfl
    exact tag_mod pr co x
  intro h
  exact (Nat.ModEq.cancel_right_of_coprime co.symm
    ((tag_mod pr co x).symm.trans h)).eq_of_lt_of_lt (tag_lt pr co x) fl

lemma tag_coprime (pr : 1 < l) (co : q.Coprime l) (unit : l.Coprime x) :
    l.Coprime (tag q l x) := by
  have h : (tag q l x * q).Coprime l :=
    (tag_mod pr co x).gcd_eq.symm.trans unit.symm
  exact (h.of_dvd_left (dvd_mul_right ..)).symm

lemma tag_mem (pr : 1 < l) (co : q.Coprime l) (unit : l.Coprime x) :
    tag q l x ∈ Ico 1 l := by
  refine mem_Ico.mpr ⟨Nat.pos_of_ne_zero ?_,tag_lt pr co x⟩
  intro z
  have h := tag_coprime pr co unit
  rw [z,Nat.coprime_zero_right] at h
  omega

lemma start_bounds (pos : 0 < l) (q f d : ℕ) :
    f*q + l*d ≤ l*start q l f d ∧ l*start q l f d < f*q + l*(d+1) := by
  have low := Nat.lt_div_mul_add (a:=f*q+l-1) pos
  have high := Nat.div_mul_le_self (f*q+l-1) l
  rw [mul_comm _ l] at low high
  rw [start,mul_add,mul_add l d,mul_one]
  omega

#print axioms tag_iff
#print axioms tag_mem
#print axioms start_bounds
end
end PairEnergy
