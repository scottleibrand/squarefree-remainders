import StickIdentify
import ProfileConvergence
import FullWidth

/-! Joining the normalized moments, compact profile transfer, and window comparison.
The band coefficients are identified probabilistically in subsequent modules. -/
open Finset Filter Topology MeasureTheory
noncomputable section
namespace StickFour
open DivisorProfile PrimeLogs DeltaLimit

lemma increment_pos (J : List ℕ) : Positive (J.map Nat.succ) := by
  intro j hj
  obtain ⟨k,_,rfl⟩ := List.mem_map.mp hj
  omega

theorem moment_limit (J : List ℕ) :
    Tendsto (fun x => average x fun n => (J.map (moment x n)).prod) atTop
      (𝓝 (∫ ω, (J.map (fun j => power ω (j+1))).prod ∂sticks)) := by
  have h := prime_to_sticks (J.map Nat.succ) (increment_pos J)
  simp only [mark,List.map_map] at h
  exact h

theorem joint : Joint := fun J => ⟨_,moment_limit J⟩

theorem full : Full := primeMoment_first

theorem bands : BandConvergence := band_of_moments joint full

theorem quadratic :
    ∃ c : ℝ, 1 / Real.pi^2 ≤ c ∧ ∀ w : ℝ, 0 < w → Tendsto (fun x : ℕ =>
      (∑ n ∈ Icc 1 x, delta n w ^ 2) / ((x:ℝ)*Real.log x)) atTop (𝓝 (w^2*c)) := by
  obtain ⟨_,c,_,_,_,hw⟩ := fromBands bands
  have h := hw 1 zero_lt_one
  rw [one_pow, one_mul] at h
  exact ⟨c,constant_lower h,hw⟩

#print axioms moment_limit
#print axioms bands
#print axioms quadratic

end StickFour
