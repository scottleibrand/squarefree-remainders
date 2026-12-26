import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Positivity

namespace ShiftGap
open Finset
def Allowed (q : ℕ) : Prop := Nat.Prime q ∧ 2 < q

def Hit (q n e : ℕ) : Prop := 2^e ≡ n [MOD q^2]

def Blocks (s : Finset ℕ) (n e : ℕ) : Prop := ∃ q ∈ s, Hit q n e

noncomputable def period (q : ℕ) := orderOf (2 : ZMod (q^2))

theorem finOrder {q : ℕ} (h : Allowed q) : IsOfFinOrder (2 : ZMod (q^2)) := by
  have hq := h.2
  let _ : NeZero (q^2) := ⟨by positivity⟩
  have h2 := (Nat.coprime_primes Nat.prime_two h.1).mpr (by omega)
  have hu := (ZMod.isUnit_iff_coprime 2 (q^2)).mpr (h2.pow_right 2)
  simpa using hu.isOfFinOrder

theorem periodic {q e a : ℕ} (h : Allowed q) :
    2^e ≡ 2^a [MOD q^2] ↔ e ≡ a [MOD period q] := by
  rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat,
    (finOrder h).pow_eq_pow_iff_modEq]
  rfl


def covers (s : Finset ℕ) (n k : ℕ) := ∀ j ∈ Icc 1 k, Blocks s n j
def works (e n : ℕ) := 2^e < n ∧ Squarefree (n-2^e)
def waiting (k n : ℕ) := 1 < n ∧ Odd n ∧ ∀ e ∈ Icc 1 k, ¬ works e n

lemma blocked {p n e : ℕ} (hp : Allowed p) (hit : Hit p n e) : ¬works e n := by
  intro w
  have dv := (Nat.modEq_iff_dvd' w.1.le).mp hit
  rw [pow_two] at dv
  exact Nat.squarefree_iff_prime_squarefree.mp w.2 _ hp.1 dv


end ShiftGap
