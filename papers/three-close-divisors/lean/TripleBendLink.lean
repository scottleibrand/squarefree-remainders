import TripleCentred
import TripleArrivalDensity
import BendPhysical

/- Compare the two finite integrals directly. This includes every step
   and the end charge at index r-1 with d r supplied by the schedule. -/
namespace TripleCount
open Real Set MeasureTheory AiryODE Occupation
noncomputable section

variable {r : ℕ} {d : ℕ → ℝ}

lemma volumeEquality (d : ℕ → ℝ) (r : ℕ) (E : Set ℝ) :
    weightIntegral d (paths d r E) =
      ∫ x in Bend.paths d 0 r E, Bend.density d (fee d) 0 x := by
  have sets : Bend.paths d 0 r E = paths d r E := by
    simp only [Bend.paths,zero_add]
    rfl
  rw [sets,weightIntegral]
  congr 1
  ext x
  unfold charged proposal charge Bend.density fee
  simp only [zero_add,neg_sub]
  rfl

/-- Check the two independent integrations in terms of the same final
    endpoint density. No change in variance, timing or initial law. -/
theorem scalarEquality (d : ℕ → ℝ) (n : ℕ) (pd : ∀ i ≤ n+1, 0 < d i)
    {H : ℝ} (ph : 0 ≤ H) :
    (∫ x in Bend.paths d 0 (n+1) (Icc H (2*H)), Bend.density d (fee d) 0 x) =
      ∫ y in Icc H (2*H), densityAt d n y := by
  rw [←volumeEquality,densityMass pd ph]

theorem lowerIntegral (B : Bend.Box) {τ D V : ℝ} (ht : 0 < τ) (hD : 0 < D) (hv : 0 ≤ V) :
    ∃ C M : ℝ, 0 < C ∧ 0 < M ∧
    ∀ {H : ℝ} (_ : 0 < H) (_ : M ≤ H) {σ : ℝ} {s b : ℕ → ℝ} {m n : ℕ},
      Bend.Schedule B τ D V H σ s (fee s) b m n →
      exp (-(Bend.costSum s b m n / H^2) - 5/6 * log (H^3) - C) ≤
        weightIntegral s (paths s (m+n) (Icc H (2*H))) := by
  obtain ⟨C,M,pc,pm,k⟩ := Bend.physical_lower B ht hD hv
  refine ⟨C,M,pc,pm,?_⟩
  intro H ph large σ s b m n sched
  rw [volumeEquality]
  exact k ph large sched
end
end TripleCount
#print axioms TripleCount.volumeEquality
#print axioms TripleCount.scalarEquality
#print axioms TripleCount.lowerIntegral
