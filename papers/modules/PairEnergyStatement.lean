import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.Order.Interval.Finset.Nat

/-! Moment on actual solutions. The right-hand count only uses a
short interval and a free translation modulo q. -/
namespace PairEnergy
open Finset
open scoped Classical
noncomputable section

abbrev Quad := (ℕ × ℕ) × (ℕ × ℕ)

def entries (n : Quad) : Finset ℕ := {n.1.1,n.1.2,n.2.1,n.2.2}

def good (n : Quad) := 3 ≤ (entries n).card

def invsq (q x a : ℕ) := ((x : ZMod q) - (a : ZMod q))⁻¹ ^ 2

def admissible (q : ℕ) (n : Quad) (a : ℕ) :=
  good n ∧ (∀ x ∈ entries n, IsUnit ((x : ZMod q) - (a : ZMod q))) ∧
    invsq q n.1.1 a + invsq q n.1.2 a =
    invsq q n.2.1 a + invsq q n.2.2 a

def quads (A : Finset ℕ) : Finset Quad := (A ×ˢ A) ×ˢ (A ×ˢ A)

def placements (q Z : ℕ) : Finset (Quad × ℕ) :=
  (quads (Icc 1 (2*Z)) ×ˢ range q).filter fun z => admissible q z.1 z.2

def translations (q Z : ℕ) := (placements q Z).card

def estimate : Prop :=
  ∀ {q Q Z H : ℕ} {L A : Finset ℕ} {t : ZMod q} {h : ℕ → ℕ},
    8*Q^2*Z < q →
    (∀ l ∈ L, 1 < l ∧ Q < l ∧ l ≤ 2*Q ∧ q.Coprime l) →
    (∀ x ∈ A, x ∈ Icc 1 (Q*Z)) →
    (∀ l ∈ L, ∀ x ∈ A, l.Coprime x) →
    IsUnit t →
    (∀ x ∈ A, h x ∈ Icc 1 H ∧ (h x : ZMod q)*(x : ZMod q)^2 = t) →
    L.card*Z*A.card^4 ≤ 16384*L.card*Z*H^2*Q^4 + 32*H*Q^3*translations q Z

end
end PairEnergy
