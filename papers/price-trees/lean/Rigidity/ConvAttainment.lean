import Rigidity.ConvFork

/-! Exact local tilt attainment, including input laws with zeros and
any real tilt. No independence between the two child vectors is needed. -/
namespace Rigidity
open Finset Real
open scoped Classical
noncomputable section
variable {k : ℕ} {L : SplitRows k} {i : Slot k}
  {z : ℝ} {μ : BitColumn k → ℝ}

private theorem resample_entropy (hc : canonicalRows L) (hμ : ∀ x, 0 ≤ μ x) :
    partitionEntropy (forkResample L i z μ) (pressLetters L (pressBranch L i)) =
      partitionEntropy μ (pressLetters L (pressDesc L i)) -
        ∑ u, forkLaw L i z μ u * log (forkWeight L i z u.1 u.2) := by
  rw [forkResample,partitionEntropy_push,
    pressEntropy_congr _ (forkView_iff hc hμ)]
  have he (u : BitColumn k × Fin 3) :
      forkLaw L i z μ u * log (blockMass (forkLaw L i z μ) (forkView L i) u) =
        forkLaw L i z μ u * log (blockMass μ (pressLetters L (pressDesc L i)) u.1) +
        forkLaw L i z μ u * log (forkWeight L i z u.1 u.2) := by
    by_cases hu : forkLaw L i z μ u = 0
    · simp [hu]
    obtain ⟨hu₁,hu₂⟩ := forkLaw_pos hμ hu
    have ht := pressBlock_pos hμ (pressLetters_equiv L (pressDesc L i)) hu₁.ne'
    rw [forkView_mass,log_mul ht.ne' hu₂.ne',mul_add]
  unfold partitionEntropy
  simp_rw [he]
  rw [sum_add_distrib,forkLaw_sum L i z μ (fun x => log (blockMass μ (pressLetters L (pressDesc L i)) x))]
  ring

private theorem total_zero (L : SplitRows k) (i : Slot k) (z : ℝ) (μ : BitColumn k → ℝ)
    (S : SplitSet k) :
    (∑ u, if pressLetters L S (pressBlack k) u.1 then forkLaw L i z μ u else 0) =
      pressZero L S μ := by
  simpa only [pressZero,blockMass,mul_ite,mul_one,mul_zero] using
    forkLaw_sum L i z μ (fun x => if pressLetters L S (pressBlack k) x then 1 else 0)


private theorem resample_log (hμ : ∀ x, 0 ≤ μ x) :
    (∑ u, forkLaw L i z μ u * log (forkWeight L i z u.1 u.2)) =
      z * pressZero L (pressBranch L i) (forkResample L i z μ) -
      log 2 * (pressZero L (pressChild L i false) μ + pressZero L (pressChild L i true) μ) +
      pressD z * pressZero L (pressDesc L i) μ := by
  rw [← forkResample_event,← total_zero L i z μ,← total_zero L i z μ,
    ← total_zero L i z μ,← sum_add_distrib,mul_sum,mul_sum,mul_sum,← sum_sub_distrib,
    ← sum_add_distrib]
  refine sum_congr rfl fun u _ => ?_
  by_cases hu : forkLaw L i z μ u = 0
  · simp [hu]
  rw [forkWeight_log (forkLaw_pos hμ hu).2]
  unfold pressFree
  split_ifs <;> ring

theorem root_attainment (k : ℕ) : rootAttainment k := by
  intro L hc n i hi μ hμ z
  refine ⟨forkResample L i z μ,forkResample_legal hi hμ,forkResample_desc L i z μ,?_⟩
  rw [resample_entropy hc hμ.1.1,resample_log hμ.1.1]
  ring

end
end Rigidity
