import OAI.NumberTheory.Vojta.Unbounded.SharpHigherAbc
import FillingAnswer

/-! Link the two independently developed proofs by definitional equality. -/
namespace Preset.Filling

theorem height_input : Pack.Source.SharpHigherAbc :=
  OAI.NumberTheory.Vojta.Unbounded.sharp_higher_abc

theorem squarefree_digits (α : ℝ) (hα : 0 < α) :
    Preset.conclusion (fraction α) :=
  (from_sharp height_input α hα).1

theorem half_prescribed : Preset.conclusion (fun H f => H ≤ 2*f) :=
  half_digits height_input

open Finset Real
open scoped Classical

theorem count_completions (α η : ℝ) (hα : 0 < α) (hη : 0 < η) :
    ∃ J : ℕ, ∀ (H : ℕ) (s u : Finset ℕ),
      J ≤ H → s ⊆ Ioc 0 H → u ⊆ Ioc 0 H → Disjoint u s → α * H ≤ s.card →
      |(((s.powerset.filter fun t =>
        Squarefree (1 + (∑ i ∈ u, (2:ℕ)^i) + ∑ i ∈ t, (2:ℕ)^i)).card : ℝ)
        - (8/π^2)*2^s.card)| ≤ η*2^s.card :=
  squarefree_digits α hα η hη

#print axioms count_completions
#print count_completions
#print axioms OAI.NumberTheory.Vojta.Unbounded.sharp_higher_abc
#print axioms height_input
#print axioms squarefree_digits
#print axioms half_prescribed
#print squarefree_digits
#print Preset.conclusion
#print Preset.accepted
#print fraction
end Preset.Filling
