import BudgetPeakBase
import SlopeConclusion

/-! The two ends never reach the mean at fixed width. Wider buffers
eventually guarantee every fixed smaller fraction. -/
namespace BudgetPeak
open Finset Filter Real BinaryLayer PowerStatement JointStatement ExceptionQuestion BudgetStatement
open ShiftGap.Envelope (θ)
open BudgetPeakStatement (β)
open scoped Classical Topology
noncomputable section
variable {r k K h n : ℕ} {a b c : ℝ}


theorem first : β 1 = θ := by
  obtain ⟨_,_,below,above,_⟩ := SlopeStatement.result
  have a := (precise 1 le_rfl).2.2.2
  apply le_antisymm
  · by_contra! lt
    obtain ⟨z,l,h⟩ := exists_between lt
    exact (above z l).2.2 (a.1 z h)
  · by_contra! lt
    obtain ⟨z,l,h⟩ := exists_between lt
    exact a.2 z l ⟨2/3,by norm_num,below z h _ (by norm_num)⟩

theorem approach {a : ℝ} (lt : a < 8/π^2) :
    ∀ᶠ r : ℕ in atTop, a < β r := by
  obtain ⟨b,lo,hi⟩ := exists_between lt
  obtain ⟨K,kp,mid⟩ := RangeStatement.uniform _ (sub_pos.mpr hi)
  filter_upwards [eventually_ge_atTop K] with r kr
  have rp : 1 ≤ r := by omega
  refine (iff_lt rp a).mp ((Budget.at_interval rp a).mpr
    ⟨b,lo,Budget.smaller (Budget.interior_rare mid) ?_⟩)
  rintro n ⟨_,k,le,fit,drop⟩
  refine ⟨k,kr.trans le,by omega,Or.inr ?_⟩
  exact lt_of_lt_of_le (by linarith only [drop] :
    8/π^2-b < -(fraction k n - 8/π^2)) (neg_le_abs _)

theorem limit : Tendsto β atTop (𝓝 (8/π^2)) := by
  refine tendsto_order.2 ⟨fun _ lt => approach lt,?_⟩
  intro b lt
  filter_upwards [eventually_ge_atTop 1] with r rp
  have g : 0 < BufferStatement.gap r := by unfold BufferStatement.gap; split <;> positivity
  exact (bounds rp).2.trans_lt ((sub_lt_self _ g).trans lt)

theorem onset : BudgetPeakStatement.onset := by
  have ex : ∃ r, 1 ≤ r ∧ 0 < β r :=
    ((eventually_ge_atTop 1).and (approach (a:=0) (by positivity))).exists
  let R := Nat.find ex
  have atR : 1 ≤ R ∧ 0 < β R := Nat.find_spec ex
  have tail (r : ℕ) (rp : 1 ≤ r) : 0 < β r ↔ R ≤ r :=
    ⟨fun y => Nat.find_min' ex ⟨rp,y⟩,
      fun le => atR.2.trans_le (monotone atR.1 le)⟩
  refine ⟨R,atR.1,?_,tail⟩
  rw [← first,tail 1 le_rfl]
  exact ⟨fun e => e.le,fun le => le_antisymm le atR.1⟩

#print axioms first
#print axioms limit
#print axioms onset
end
end BudgetPeak

namespace BudgetPeakStatement

theorem result : conclusion :=
  ⟨BudgetPeak.precise,⟨BudgetPeak.first,fun _ _ => BudgetPeak.monotone,
    fun _ => BudgetPeak.bounds,BudgetPeak.limit⟩,BudgetPeak.onset⟩

#print axioms result
end BudgetPeakStatement
