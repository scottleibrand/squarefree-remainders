import ChainCount

/-! Costs at different common ancestors can be added, including when the
ancestors are nested. It is important that each coefficient is counted
only once. -/

namespace Ties
open Finset
noncomputable section
variable {X B : Type} [DecidableEq X]

/-- A residual internal coefficient is positive in magnitude on a
nonempty subtree. One extra split removes at least three fifths. -/
structure Residual (X : Type) [DecidableEq X] where
  valid : Finset X → Prop
  d : Finset X → ℝ
  nn : ∀ a, valid a → 0 ≤ d a
  shrink : ∀ a b, valid a → valid b → a.Nonempty → a ⊂ b → d b ≤ 2/5 * d a

def Residual.bill (D : Residual X) (a b : Finset X) : ℝ :=
  D.d (a ∩ b) + D.d (a ∪ b) - D.d a - D.d b

theorem Residual.pay (D : Residual X) {a b : Finset X}
    (ha : D.valid a) (hb : D.valid b) (hi : D.valid (a ∩ b)) (hu : D.valid (a ∪ b))
    (hne : Cross a b → (a ∩ b).Nonempty) :
    0 ≤ D.bill a b ∧ (Cross a b → D.d (a ∩ b) / 5 ≤ D.bill a b) := by
  unfold bill
  by_cases h : a ⊆ b
  · rw [inter_eq_left.mpr h, union_eq_right.mpr h]
    exact ⟨by linarith,fun hh => (hh.1 h).elim⟩
  by_cases h' : b ⊆ a
  · rw [inter_eq_right.mpr h',union_eq_left.mpr h']
    exact ⟨by linarith,fun hh => (hh.2 h').elim⟩
  have h₁ : a ∩ b ⊂ a := ⟨inter_subset_left,fun e => h (e.trans inter_subset_right)⟩
  have h₂ : a ∩ b ⊂ b := ⟨inter_subset_right,fun e => h' (e.trans inter_subset_left)⟩
  have x := D.shrink _ _ hi ha (hne ⟨h,h'⟩) h₁
  have y := D.shrink _ _ hi hb (hne ⟨h,h'⟩) h₂
  have z := D.nn _ hu
  have w := D.nn _ hi
  constructor
  · linarith
  · intro _
    linarith

/-- A finite collection of tests with a modular part and one
subtracted coefficient at each vertex. -/
structure Ledger (X B : Type) [DecidableEq X] [Fintype B] where
  legal : Finset X → Prop
  cost : Finset X → ℝ
  base : Finset X → ℝ
  region : B → Finset X
  loss : B → Residual X
  nn : ∀ a, legal a → 0 ≤ cost a
  meet : ∀ a b, legal a → legal b → legal (a ∩ b)
  join : ∀ a b, legal a → legal b → legal (a ∪ b)
  modular : ∀ a b, legal a → legal b → base a + base b = base (a ∩ b) + base (a ∪ b)
  formula : ∀ a, legal a → cost a = base a - ∑ v, (loss v).d (a ∩ region v)
  localOK : ∀ v a, legal a → (loss v).valid (a ∩ region v)
  rooted : ∀ v a b, legal a → legal b → Cross (a ∩ region v) (b ∩ region v) →
    ((a ∩ region v) ∩ (b ∩ region v)).Nonempty

variable [Fintype B]
namespace Ledger
variable (Q : Ledger X B)

def charge (v : B) (a b : Finset X) : ℝ :=
  (Q.loss v).bill (a ∩ Q.region v) (b ∩ Q.region v)

theorem pay {a b : Finset X} (v : B) (ha : Q.legal a) (hb : Q.legal b) :
    0 ≤ Q.charge v a b ∧ (Cross (a ∩ Q.region v) (b ∩ Q.region v) →
      (Q.loss v).d ((a ∩ b) ∩ Q.region v) / 5 ≤ Q.charge v a b) := by
  have hi : (a ∩ Q.region v) ∩ (b ∩ Q.region v) = (a ∩ b) ∩ Q.region v := by
    ext; simp
  have hu : (a ∩ Q.region v) ∪ (b ∩ Q.region v) = (a ∪ b) ∩ Q.region v := by
    ext; simp; tauto
  rw [← hi]
  exact (Q.loss v).pay (Q.localOK v a ha) (Q.localOK v b hb)
    (hi.symm ▸ Q.localOK v _ (Q.meet a b ha hb))
    (hu.symm ▸ Q.localOK v _ (Q.join a b ha hb)) (Q.rooted v _ _ ha hb)

theorem aggregate {a b : Finset X} (ha : Q.legal a) (hb : Q.legal b) :
    ∑ v, Q.charge v a b ≤ Q.cost a + Q.cost b := by
  have m := Q.modular a b ha hb
  have x := Q.nn _ (Q.meet _ _ ha hb)
  have y := Q.nn _ (Q.join _ _ ha hb)
  have I (v : B) : (a ∩ Q.region v) ∩ (b ∩ Q.region v) = (a ∩ b) ∩ Q.region v := by
    ext; simp
  have U (v : B) : (a ∩ Q.region v) ∪ (b ∩ Q.region v) = (a ∪ b) ∩ Q.region v := by
    ext; simp; tauto
  simp only [charge,Residual.bill,I,U,sum_add_distrib,sum_sub_distrib]
  rw [Q.formula a ha,Q.formula b hb]
  rw [Q.formula _ (Q.meet _ _ ha hb)] at x
  rw [Q.formula _ (Q.join _ _ ha hb)] at y
  linarith

end Ledger
#print axioms Ledger.pay
#print axioms Ledger.aggregate
end
end Ties
