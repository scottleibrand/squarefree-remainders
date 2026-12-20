import TwinTotal
import GapBase
import Mathlib.Data.Nat.ChineseRemainder

/-! A finite squarefree sieve indexed by subsets of the primes.
The square divisor corresponding to A is (rad A)^2. -/
namespace PairBound.Correlation
open Finset
open scoped Classical
noncomputable section

variable {P A B : Finset ℕ} {p n q r X h T : ℕ}

def Primes (P : Finset ℕ) := ∀ p ∈ P, Nat.Prime p
def rad (A : Finset ℕ) := ∏ p ∈ A, p
def sign (A : Finset ℕ) := (-1:ℝ)^A.card
def pairs (P : Finset ℕ) := P.powerset ×ˢ P.powerset
def valid (h : ℕ) (A B : Finset ℕ) := ∀ p ∈ A ∩ B, p^2 ∣ h
def prob (h : ℕ) (A B : Finset ℕ) : ℝ :=
  if valid h A B then ((rad (A ∪ B) : ℝ)^2)⁻¹ else 0
def hits (X h q r : ℕ) :=
  (range X).filter fun i => q^2 ∣ h+1+i ∧ r^2 ∣ 1+i

lemma Primes.sub (u : Primes P) (s : A ⊆ P) : Primes A := fun p hp => u p (s hp)
lemma Primes.union (a : Primes A) (b : Primes B) : Primes (A ∪ B) := by
  intro p hp
  exact (mem_union.mp hp).elim (a p) (b p)
lemma Primes.pos (a : Primes A) : 0 < rad A := prod_pos fun p hp => (a p hp).pos

lemma Primes.mem (a : Primes A) (pp : p.Prime) : p ∣ rad A ↔ p ∈ A := by
  refine ⟨fun d => ?_,fun z => dvd_prod_of_mem (fun x => x) z⟩
  by_contra ne
  have u : p.Coprime (rad A) := Nat.Coprime.prod_right (fun q hq =>
    (Nat.coprime_primes pp (a q hq)).mpr (fun e => ne (e ▸ hq)))
  exact pp.coprime_iff_not_dvd.mp u d

lemma Primes.inj (u : Primes P) : Set.InjOn rad ↑P.powerset := by
  intro A a B b eq
  have g := mem_powerset.mp a
  have f := mem_powerset.mp b
  ext p
  by_cases pp : p.Prime
  · rw [← (u.sub g).mem pp,← (u.sub f).mem pp,eq]
  exact iff_of_false (fun h => pp (u p (g h))) (fun h => pp (u p (f h)))

lemma Primes.squares (a : Primes A) :
    (rad A)^2 ∣ n ↔ ∀ p ∈ A, p^2 ∣ n := by
  refine ⟨fun d p hp => (pow_dvd_pow_of_dvd ((a.mem (a p hp)).mpr hp) 2).trans d,?_⟩
  intro h
  induction A using Finset.induction_on with
  | empty => simp [rad]
  | @insert p A hp ih =>
    have b := a.sub (subset_insert p A)
    have pr := a p (mem_insert_self ..)
    have co := (pr.coprime_iff_not_dvd.mpr (mt (b.mem pr).mp hp)).pow 2 2
    rw [rad,prod_insert hp,mul_pow]
    exact co.mul_dvd_of_dvd_of_dvd (h p (mem_insert_self ..))
      (ih b (fun q hq => h q (mem_insert_of_mem hq)))

lemma Primes.cong (a : Primes A) {x y : ℕ} :
    x ≡ y [MOD (rad A)^2] ↔ ∀ p ∈ A, x ≡ y [MOD p^2] := by
  constructor
  · intro e p hp
    exact e.of_dvd (pow_dvd_pow_of_dvd ((a.mem (a p hp)).mpr hp) 2)
  intro e
  rcases le_total x y with l|l
  · exact (Nat.modEq_iff_dvd' l).mpr (a.squares.mpr (fun p hp =>
      (Nat.modEq_iff_dvd' l).mp (e p hp)))
  exact ((Nat.modEq_iff_dvd' l).mpr (a.squares.mpr (fun p hp =>
    (Nat.modEq_iff_dvd' l).mp (e p hp).symm))).symm

end
end PairBound.Correlation
