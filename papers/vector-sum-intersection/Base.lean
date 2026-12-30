import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FinCases

open Finset
namespace Two
variable {I H : Type} [Fintype H] [DecidableEq H]
def supp (x : H → ℕ) : Finset H := univ.filter (fun h => 0 < x h)
structure System (I H : Type) [Fintype H] (q : ℕ) where
  x : I → H → ℕ
  y : I → H → ℕ
  sx : ∀ i, (supp (x i)).card ≤ 2
  sy : ∀ i, (supp (y i)).card ≤ 2
  own : ∀ i h, x i h + y i h ≤ q
  hit : ∀ i j, i ≠ j → ∃ h, q < x i h + y j h
variable {q : ℕ} (s : System I H q)
def central (i : I) (a b : H) : Prop :=
  0 < s.x i a ∧ 0 < s.y i a ∧ 0 < s.x i b ∧ 0 < s.y i b

theorem pair (x : H → ℕ) (sx : (supp x).card ≤ 2) {a b : H}
    (ne : a ≠ b) (ha : 0 < x a) (hb : 0 < x b) (h : H) (hh : 0 < x h) :
    h = a ∨ h = b := by
  have sub : ({a,b} : Finset H) ⊆ supp x := by
    intro z hz
    simp at hz
    rcases hz with rfl|rfl
    · simp [supp, ha]
    · simp [supp, hb]
  have eq := eq_of_subset_of_card_le sub (by simpa [ne] using sx)
  have : h ∈ supp x := by simp [supp, hh]
  rw [← eq] at this
  simpa using this

omit [DecidableEq H] in
theorem cross {i j : I} (n : i ≠ j) :
    ∃ a b : H, a ≠ b ∧ 0 < s.x i a ∧ 0 < s.y j a ∧
      0 < s.x j b ∧ 0 < s.y i b ∧ s.x j a < s.x i a ∧ s.x i b < s.x j b ∧
      s.y i a < s.y j a ∧ s.y j b < s.y i b := by
  obtain ⟨a,ha⟩ := s.hit i j n
  obtain ⟨b,hb⟩ := s.hit j i n.symm
  have := s.own i a
  have h := s.own j a
  have k := s.own i b
  have l := s.own j b
  exact ⟨a,b,fun e => by subst b; omega,by omega⟩
end Two
