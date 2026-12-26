import BudgetCeiling
import BudgetGrow

/-! Testing the first allowed weight suffices on the lower side. -/
namespace Budget
open Finset Filter Real BinaryLayer PowerStatement JointStatement ExceptionQuestion BudgetStatement
open ShiftGap.Envelope (Good)
open RosterStatement (weight)
open Probe (band total)
open scoped Classical
noncomputable section
variable {r k K h n j X : ℕ} {P : Finset ℕ} {a b c γ δ η ε M : ℝ}


lemma early (rp : 1 ≤ r) (lt : a < b) (fb : floorAt r b) :
    rare (BudgetStatement.left r a) := by
  obtain ⟨c,ac,cb⟩ := exists_between lt
  obtain ⟨γ,gp,ev⟩ := front rp cb fb
  obtain ⟨J,z⟩ := eventually_atTop.mp ev
  refine available gp (sub_pos.mpr ac) (fun _ => r)
    (K:=r) (fun _ => Or.inl le_rfl) (bounded_height J) ?_
  intro n odd _ hi P pr cost
  rw [add_sub_cancel]
  exact z _ (le_of_not_gt hi) n odd rfl P pr cost

theorem at_left (rp : 1 ≤ r) (a : ℝ) : criterion r a ↔ works (BudgetStatement.left r) a := by
  constructor
  · rintro ⟨b,lt,fb⟩
    obtain ⟨c,ac,cb⟩ := exists_between lt
    exact ⟨c,ac,early rp cb fb⟩
  rintro ⟨b,lt,z⟩
  obtain ⟨c,ac,cb⟩ := exists_between lt
  exact ⟨c,ac,force rp cb (Or.inl z)⟩

lemma up (ok : criterion r a) (le : r ≤ k) : criterion k a := by
  obtain ⟨b,lt,fb⟩ := ok
  obtain ⟨c,ac,cb⟩ := exists_between lt
  exact ⟨c,ac,grow le cb fb⟩

lemma strips (rp : 1 ≤ r) (lt : a < b) (fb : floorAt r b) (K : ℕ) :
    rare (fun n => ∃ j ∈ Icc r K, BudgetStatement.left j a n ∨ BudgetStatement.right j a n) := by
  refine collect (Icc r K) (fun j n => BudgetStatement.left j a n ∨ BudgetStatement.right j a n) ?_
  intro j hj
  have l := (mem_Icc.mp hj).1
  obtain ⟨c,ac,cb⟩ := exists_between lt
  have fc := grow l cb fb
  exact both (early (rp.trans l) ac fc) (late (rp.trans l) ac fc)

#print axioms early
#print axioms at_left
#print axioms up
#print axioms strips
end
end Budget
