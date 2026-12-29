import ProfileConvergence
import PrimeMoments

/-! The divisor profiles satisfy the hypotheses of the fixed-band theorem. -/
open Filter Topology
noncomputable section
namespace DeltaLimit

theorem bandConvergence : BandConvergence := by
  apply DivisorProfile.band_of_moments
  · intro J
    have h := primeMoment_limit (J.map Nat.succ) (by
      intro j hj
      obtain ⟨k,_,rfl⟩ := List.mem_map.mp hj
      omega)
    simp only [List.map_map] at h
    exact h
  · exact primeMoment_first

#print axioms bandConvergence
end DeltaLimit
