import BudgetCompression
import BudgetMirror
import BudgetForce

/-! The top edge has an extra omission. It makes room for the choice of
the largest omitted exponent. The other r omissions carry the comparison. -/
namespace Budget
open Finset Filter Real BinaryLayer PowerStatement JointStatement ExceptionQuestion BudgetStatement
open ShiftGap.Envelope (Good)
open RosterStatement (weight)
open Probe (band total)
open scoped Classical
noncomputable section
variable {r k K h n j X : ℕ} {P : Finset ℕ} {a b c γ δ η ε M : ℝ}


lemma bounded_height (K : ℕ) : rare (fun n => H n < K) := by
  refine bands (by norm_num : (0:ℝ) < 1) (by norm_num : (0:ℝ) < 1/2) (by norm_num) ?_
  filter_upwards [eventually_ge_atTop K] with h large
  have u : band (fun n => H n < K) h ≤ band (fun _ => False) h :=
    Probe.band_mono (fun n m l =>
      l.not_ge (large.trans (Nat.le_log_of_pow_le (by decide) (mem_Ioc.mp m).1.le)))
  apply u.trans
  simp only [band,filter_false,card_empty,Nat.cast_zero]
  positivity

lemma late (rp : 1 ≤ r) (lt : a < b) (fb : floorAt r b) :
    rare (BudgetStatement.right r a) := by
  obtain ⟨c,ac,cb⟩ := exists_between lt
  obtain ⟨γ,gp,no⟩ := reflected rp cb fb
  refine available gp (sub_pos.mpr ac) (fun h => h-(r+1))
    (K:=r+1) (fun h => Or.inr (by omega)) no ?_
  intro n odd ht avoid P pr cost
  rw [add_sub_cancel]
  exact le_of_not_gt fun low => avoid ⟨odd,ht,P,pr,cost,low⟩

theorem at_right (rp : 1 ≤ r) (a : ℝ) : criterion r a ↔ works (BudgetStatement.right r) a := by
  constructor
  · rintro ⟨b,lt,fb⟩
    obtain ⟨c,ac,cb⟩ := exists_between lt
    exact ⟨c,ac,late rp cb fb⟩
  rintro ⟨b,lt,z⟩
  obtain ⟨c,ac,cb⟩ := exists_between lt
  exact ⟨c,ac,force rp cb (Or.inr z)⟩

#print axioms bounded_height
#print axioms late
#print axioms at_right
end
end Budget
