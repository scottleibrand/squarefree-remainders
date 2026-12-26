import CorrectionSurvive

namespace CorrectionStatement
theorem result : conclusion :=
  ⟨Correction.valid,PrimeLaw.μ,PrimeLaw.distance,PrimeLaw.all,
    Correction.independent,Correction.calibrate⟩

#print axioms result
end CorrectionStatement
