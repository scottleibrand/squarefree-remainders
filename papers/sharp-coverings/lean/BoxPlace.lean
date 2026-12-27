import BoxDigit
import Mathlib.Data.Nat.ModEq

namespace Protected
open Finset
noncomputable section

def digit (p i x : ℕ) := x / p^i % p
def allowed (A : Axis) (p i : ℕ) := range p \ A.bans i
def clean (A : Axis) (p n x : ℕ) := ∀ i < n, digit p i x ∉ A.bans i
def append (p n x r : ℕ) := x % p^n + p^n * r

lemma allowed_card {A : Axis} {p : ℕ} (ha : Legal A p) (i : ℕ) :
    (allowed A p i).card = p - (A.bans i).card := by
  rw [allowed,card_sdiff_of_subset (ha.1 i).1,card_range]

lemma allowed_nonempty {A : Axis} {p : ℕ} (ha : Legal A p) (i : ℕ) :
    (allowed A p i).Nonempty := by
  rw [←card_pos,allowed_card ha]
  exact Nat.sub_pos_of_lt (ha.1 i).2

lemma mod_down {p n m x y : ℕ} (hm : m ≤ n) (h : x ≡ y [MOD p^n]) :
    x ≡ y [MOD p^m] := h.of_dvd (pow_dvd_pow p hm)

lemma digit_eq {p n i x y : ℕ} (hi : i < n) (h : x ≡ y [MOD p^n]) :
    digit p i x = digit p i y := by
  have z := mod_down (m := i+1) hi h
  rw [Nat.ModEq,pow_succ] at z
  rw [digit,digit,←Nat.mod_mul_right_div_self,←Nat.mod_mul_right_div_self y,z]

lemma paste_mod (p n x r : ℕ) : append p n x r ≡ x [MOD p^n] := by
  simp [Nat.ModEq,append]

lemma paste_digit {p n x r : ℕ} (hr : r < p) :
    digit p n (append p n x r) = r := by
  have pp := pow_pos (Nat.zero_lt_of_lt hr) n
  rw [digit,append,Nat.add_mul_div_left _ _ pp,Nat.div_eq_of_lt (Nat.mod_lt _ pp),zero_add,
    Nat.mod_eq_of_lt hr]

lemma paste_clean {p n x r : ℕ} {A : Axis} (hr : r ∈ allowed A p n) (hx : clean A p n x) :
    clean A p (n+1) (append p n x r) := by
  obtain ⟨h,k⟩ := mem_sdiff.mp hr
  intro i hi
  by_cases g : i = n
  · rw [g,paste_digit (mem_range.mp h)]
    exact k
  have le : i < n := by omega
  rw [digit_eq le (paste_mod ..)]
  exact hx i le

theorem digits_iff {p n x y : ℕ} :
    x ≡ y [MOD p^n] ↔ ∀ i < n, digit p i x = digit p i y := by
  refine ⟨fun h i hi => digit_eq hi h,?_⟩
  induction n with
  | zero => simp [Nat.ModEq,Nat.mod_one]
  | succ n ih =>
    intro e
    have g := ih (fun i h => e i (by omega))
    have h := e n (by omega)
    rw [Nat.ModEq,Nat.mod_pow_succ,Nat.mod_pow_succ (x:=y),g]
    exact congrArg (fun i => y % p^n + p^n * i) h

#print axioms digits_iff
end
end Protected
