import SlopeTogether

namespace SlopeStatement
open Slope ShiftGap.Envelope ExceptionQuestion

theorem result : conclusion := by
  refine ⟨nonneg,small_cover,fun _ lt => Slope.below lt,fun _ lt => exceeds lt,?_⟩
  constructor
  · intro tp
    obtain ⟨a,ap,lt⟩ := exists_between tp
    exact ⟨a,ap,2/3,by norm_num,Slope.below lt _ (by norm_num)⟩
  rintro ⟨a,ap,s⟩
  exact ap.trans_le (le_of_not_gt fun lt => (exceeds lt).2.2 s)

#print axioms result
end SlopeStatement
