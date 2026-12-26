import PrimeLawTypical

namespace PrimeLawStatement
theorem result : conclusion :=
  ⟨PrimeLaw.exact,PrimeLaw.local_law,PrimeLaw.recurrence,
    PrimeLaw.μ,PrimeLaw.distance,PrimeLaw.vanishing,PrimeLaw.all⟩

#print axioms result
end PrimeLawStatement
