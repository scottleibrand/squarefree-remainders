import PrefixMoments

/-! The complete no-success and arbitrary-prefix conclusions. -/
namespace PrefixStatement

theorem result : conclusion := ⟨ZeroStatement.result,Stopping.failures,Stopping.fractions⟩

#print axioms result
end PrefixStatement
