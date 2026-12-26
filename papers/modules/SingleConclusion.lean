import SingleMoments

/-! Full result, including the last omission and the no-success criterion. -/
namespace SingleStatement

theorem result : conclusion :=
  ⟨DyadicStatement.result,PrefixStatement.result,SingleOmission.statistics,SingleOmission.moments⟩

#print axioms result
end SingleStatement
