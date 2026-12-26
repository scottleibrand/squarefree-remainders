import RangeConclusion
import CutoffBoundary

/-! The interior estimate has a power saving. The finitely many remaining
counts at either end need only the fixed-count zero-density estimates. -/
namespace Cutoff
open Finset Real Filter Spread PowerStatement PrefixStatement CutoffStatement
open ZeroStatement (obstructs)
open scoped Classical Topology
noncomputable section
variable {L D K r m n : ℕ} {P Q : ℕ → Prop} {a b c d : ℝ}

theorem inside : ∃ K : ℕ, 1 < K ∧ few (misses K K) := by
  obtain ⟨K,kp,u⟩ := RangeStatement.uniform (4/π^2) (by positivity)
  refine ⟨K,kp,fun ε ep => ?_⟩
  obtain ⟨C,cp,h⟩ := u ε ep
  refine ⟨C,cp,fun X xp => le_trans ?_ (h X xp)⟩
  refine Nat.cast_le.mpr (card_le_card fun n a => ?_)
  obtain ⟨l,k,lo,hi,zero⟩ := mem_filter.mp a
  refine mem_filter.mpr ⟨l,k,lo,hi,Or.inr ?_⟩
  rw [JointStatement.fraction,zero,Nat.cast_zero,zero_div,zero_sub,abs_neg,
    abs_of_pos (by positivity : (0:ℝ) < 8/π^2)]
  exact div_lt_div_of_pos_right (by norm_num) (by positivity)

theorem criterion (L D : ℕ) :
    negligible (misses L D) ↔ ¬obstructs L ∧ ¬obstructs (D-1) := by
  refine ⟨need,?_⟩
  rintro ⟨left,right⟩
  have pos : 0 < D := by
    by_contra! z
    exact right (by rw [show D-1=0 by omega];exact NoHit.zero)
  obtain ⟨K,_,mid⟩ := inside
  have l := many (fun r n => U r n = 0) (Ico L K) (fun r m =>
    (low r).mpr (later left (mem_Ico.mp m).1))
  have u := many (fun r n => U (H n - (r+1)) n = 0) (Ico (D-1) K) (fun r m =>
    (high r).mpr (later right (mem_Ico.mp m).1))
  refine mono (either (either l u) (rare_of_few mid)) ?_
  rintro n ⟨k,a,b,e⟩
  by_cases low : k < K
  · exact .inl (.inl ⟨k,mem_Ico.mpr ⟨a,low⟩,e⟩)
  by_cases high : k+K ≤ H n
  · exact .inr ⟨k,by omega,high,e⟩
  exact .inl (.inr ⟨H n - k - 1,mem_Ico.mpr (by omega),by
    rw [show H n - (H n - k - 1 + 1) = k by omega];exact e⟩)

#print axioms inside
#print axioms criterion

end
end Cutoff
