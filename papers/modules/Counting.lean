import OrderGap
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

namespace ShiftGap
open Finset

def modulus (s : Finset ℕ) := ∏ q ∈ s, q^2

def Pattern (s A : Finset ℕ) : Prop :=
  ∀ n ∈ A, ∀ m ∈ A, ∀ q ∈ s, n ≡ m [MOD q^2]

theorem mod_pos {s : Finset ℕ} (h : ∀ q ∈ s, Allowed q) : 0 < modulus s :=
  prod_pos (fun q hq => Nat.pow_pos (h q hq).1.pos)

theorem sameClass {s : Finset ℕ} {n m : ℕ} (h : ∀ q ∈ s, Allowed q)
    (he : ∀ q ∈ s, n ≡ m [MOD q^2]) : n ≡ m [MOD modulus s] := by
  suffices ∀ a b : ℕ, a ≤ b → (∀ q ∈ s, a ≡ b [MOD q^2]) → a ≡ b [MOD modulus s] by
    rcases le_total n m with l|l
    · exact this _ _ l he
    · exact (this _ _ l (fun q hq => (he q hq).symm)).symm
  clear he
  intro a b le hs
  rw [Nat.modEq_iff_dvd' le]
  induction s using Finset.induction_on with
  | empty => simp [modulus]
  | @insert p s hp ih =>
    have hh : ∀ q ∈ s, Allowed q := fun q hq => h q (mem_insert_of_mem hq)
    have co : (p^2).Coprime (modulus s) := by
      apply Nat.Coprime.prod_right
      intro q hq
      have ne : p ≠ q := fun e => hp (e ▸ hq)
      exact (((Nat.coprime_primes (h p (mem_insert_self ..)).1 (hh q hq).1).mpr ne).pow_left
        2).pow_right 2
    rw [modulus, prod_insert hp]
    exact co.mul_dvd_of_dvd_of_dvd ((Nat.modEq_iff_dvd' le).mp (hs p (mem_insert_self ..)))
      (ih hh (fun q hq => hs q (mem_insert_of_mem hq)))

theorem classSize {s A : Finset ℕ} {X : ℕ} (hs : ∀ q ∈ s, Allowed q)
    (hA : ∀ n ∈ A, n ≤ X) (pat : Pattern s A) (le : modulus s ≤ X) :
    (A.card : ℝ) ≤ 2 * X / (modulus s : ℝ) := by
  let Q := modulus s
  have hi : A.card ≤ (range (X/Q+1)).card := by
    apply card_le_card_of_injOn (fun n => n/Q)
    · intro n hn
      exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (hA n hn)))
    intro n hn m hm he
    have eq : n % Q = m % Q := sameClass hs (pat _ hn _ hm)
    change n/Q=m/Q at he
    calc
      n = n % Q + Q * (n/Q) := (Nat.mod_add_div ..).symm
      _ = m % Q + Q * (m/Q) := by rw [eq,he]
      _ = m := Nat.mod_add_div ..
  rw [card_range] at hi
  have hpos : 0 < (Q : ℝ) := by exact_mod_cast mod_pos hs
  have hx : 1 ≤ (X : ℝ) / Q := (one_le_div hpos).mpr (by exact_mod_cast le)
  calc
    _ ≤ ((X/Q+1 : ℕ) : ℝ) := by exact_mod_cast hi
    _ ≤ (X:ℝ)/Q + 1 := by push_cast; exact add_le_add_left Nat.cast_div_le _
    _ ≤ _ := by change _ ≤ 2 * X / (Q:ℝ); rw [mul_div_assoc]; linarith

/-- A simple union bound for a set covered by a family of finite sets. -/
theorem coverCard {A S : Finset ℕ} (F : ℕ → Finset ℕ)
    (h : ∀ n ∈ A, ∃ q ∈ S, n ∈ F q) :
    (A.card : ℝ) ≤ ∑ q ∈ S, ((F q).card : ℝ) := by
  have sub : A ⊆ S.biUnion F := fun n hn => mem_biUnion.mpr (h n hn)
  have bd := (card_le_card sub).trans card_biUnion_le
  rw [← Nat.cast_sum]
  exact_mod_cast bd

end ShiftGap
