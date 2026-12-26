import BudgetPeakStatement
import BudgetConclusion

/-! Abstract the strict margin once, so there is no need to pick a
maximizing family or suppose that the supremum is attained. -/
namespace BudgetPeak
open Finset Filter Real BinaryLayer PowerStatement JointStatement ExceptionQuestion BudgetStatement
open ShiftGap.Envelope (θ)
open BudgetPeakStatement (β)
open scoped Classical Topology
noncomputable section
variable {r k K h n : ℕ} {a b c : ℝ}


lemma zero (r : ℕ) : floorAt r 0 := by
  refine ⟨1,zero_lt_one,Eventually.of_forall fun h P _ _ b => ?_⟩
  unfold score
  positivity

lemma bounded (rp : 1 ≤ r) : BddAbove {b | floorAt r b} :=
  ⟨_,fun _ mem => Budget.ceiling rp mem⟩

lemma bounds (rp : 1 ≤ r) : 0 ≤ β r ∧ β r ≤ 8/π^2 - BufferStatement.gap r :=
  ⟨le_csSup (bounded rp) (zero r),csSup_le ⟨0,zero r⟩ (fun _ mem => Budget.ceiling rp mem)⟩

theorem iff_lt (rp : 1 ≤ r) (a : ℝ) : criterion r a ↔ a < β r := by
  constructor
  · rintro ⟨b,lt,fb⟩
    exact lt.trans_le (le_csSup (bounded rp) fb)
  intro lt
  by_contra! no
  exact lt.not_ge (csSup_le ⟨0,zero r⟩ fun b fb =>
    le_of_not_gt fun big => no ⟨b,big,fb⟩)

lemma monotone (rp : 1 ≤ r) (le : r ≤ k) : β r ≤ β k := by
  by_contra! drop
  exact (lt_irrefl _) ((iff_lt (rp.trans le) _).mp
    (Budget.up ((iff_lt rp _).mpr drop) le))

lemma transfer (rp : 1 ≤ r) {E : ℝ → ℕ → Prop}
    (works_of : ∀ a b, a < b → floorAt r b → Budget.rare (E a))
    (forces : ∀ a, works E a → criterion r a) :
    BudgetPeakStatement.threshold r E := by
  constructor
  · intro a lt
    obtain ⟨b,gt,fb⟩ := (iff_lt rp a).mpr lt
    exact works_of a b gt fb
  intro a gt few
  exact (lt_irrefl _) ((iff_lt rp _).mp (forces _ ⟨a,gt,few⟩))

theorem precise : BudgetPeakStatement.precise := by
  refine fun r rp => ⟨iff_lt rp,?_,?_,?_⟩
  · exact transfer rp (fun _ _ => Budget.early rp) fun a => (Budget.at_left rp a).mpr
  · exact transfer rp (fun _ _ => Budget.late rp) fun a => (Budget.at_right rp a).mpr
  · exact transfer rp (fun _ _ => Budget.throughout rp) fun a => (Budget.at_interval rp a).mpr

#print axioms iff_lt
#print axioms monotone
#print axioms precise
end
end BudgetPeak
