import BudgetEarly

/-! A common lower threshold with arbitrary positive slack is determined
by finite lists. It is the same at each end and on the whole interval. -/
namespace Budget
open Finset Filter Real BinaryLayer PowerStatement JointStatement ExceptionQuestion BudgetStatement
open ShiftGap.Envelope (Good)
open RosterStatement (weight)
open Probe (band total)
open scoped Classical
noncomputable section
variable {r k K h n j X : ℕ} {P : Finset ℕ} {a b c γ δ η ε M : ℝ}


theorem throughout (rp : 1 ≤ r) (lt : a < b) (fb : floorAt r b) :
    rare (BudgetStatement.interval r a) := by
  have ltavg := lt.trans (strict rp fb)
  obtain ⟨K,_,mid⟩ := RangeStatement.uniform _ (sub_pos.mpr ltavg)
  apply smaller (both (bounded_height (2*K+1)) (both (strips rp lt fb K) (interior_rare mid)))
  rintro n ⟨odd,k,kr,fit,drop⟩
  rcases lt_or_ge (H n) (2*K+1) with h|h
  · exact Or.inl h
  apply Or.inr
  by_cases low : k ≤ K
  · exact Or.inl ⟨k,mem_Icc.mpr ⟨kr,low⟩,Or.inl ⟨odd,by omega,drop⟩⟩
  by_cases high : H n-k-1 ≤ K
  · refine Or.inl ⟨H n-k-1,mem_Icc.mpr ⟨by omega,high⟩,Or.inr ⟨odd,by omega,?_⟩⟩
    rwa [show H n - (H n-k-1+1) = k by omega]
  refine Or.inr ⟨k,by omega,by omega,Or.inr ?_⟩
  exact lt_of_lt_of_le (by linarith only [drop] :
    8/π^2-a < -(fraction k n - 8/π^2)) (neg_le_abs _)

theorem at_interval (rp : 1 ≤ r) (a : ℝ) :
    criterion r a ↔ works (BudgetStatement.interval r) a := by
  constructor
  · rintro ⟨b,lt,fb⟩
    obtain ⟨c,ac,cb⟩ := exists_between lt
    exact ⟨c,ac,throughout rp cb fb⟩
  rintro ⟨b,lt,z⟩
  refine (at_left rp a).mpr ⟨b,lt,smaller z ?_⟩
  rintro n ⟨odd,fit,low⟩
  exact ⟨odd,r,le_rfl,by omega,low⟩

#print axioms throughout
#print axioms at_interval
end
end Budget

namespace BudgetStatement

theorem result : conclusion :=
  fun _ rp a => ⟨Budget.at_left rp a,Budget.at_right rp a,Budget.at_interval rp a⟩

#print axioms result
end BudgetStatement
