import DyadicMoments

/-! Main end-to-end result. See DyadicLawStatement for the limiting statistics,
and DyadicStatement for the exact finite-height average bound. -/
namespace DyadicStatement

theorem result : DyadicLaw.conclusion :=
  ⟨DyadicEdge.tail,DyadicEdge.order,DyadicEdge.moments⟩

#print axioms result
end DyadicStatement
