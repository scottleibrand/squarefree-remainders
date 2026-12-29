import Rigidity.StationaryDual

/-! A stationary maximizing law from criticality alone. No passage to
weak limits of finite optimal trees or choice of balanced paths. -/
namespace Rigidity
open MeasureTheory Finset Real Filter
open scoped CompactlySupported Topology ENNReal Classical
noncomputable section
variable {X : Type} [MetricSpace X] [CompactSpace X]
  {T : Bool → C(X,X)} {r : Bool → C(X,ℝ)} {d : ℝ}
variable [MeasurableSpace X] [BorelSpace X]


theorem stationary_maximum (hr : ∀ i x, 5/2 ≤ r i x)
    (h : spectralTest T r d) : stationaryMaximum T r d := by
  have hp (i : Bool) (x : X) : 0 < r i x := by linarith [hr i x]
  obtain ⟨D⟩ := var_separate hp h
  let P := D.law hp
  have he : d ≤ P.ratio r := (le_div_iff₀ (P.cost_pos hr)).mpr (D.lower hp)
  refine ⟨⟨P,le_antisymm (P.ratio_le hr h) he⟩,?_⟩
  rintro _ ⟨Q,rfl⟩
  exact Q.ratio_le hr h

/-- Exact dual formula with continuous, normalized two-letter log laws. -/
theorem stationary_entropy_dual (P : StationaryLaw T) :
    P.entropy = sInf {y : ℝ | ∃ a : EdgePotential X,
      (∀ x, ∑ i, exp (a i x) = 1) ∧ y = -P.expected a} := by
  let S := {y : ℝ | ∃ a : EdgePotential X,
      (∀ x, ∑ i, exp (a i x) = 1) ∧ y = -P.expected a}
  have hl : ∀ y ∈ S, P.entropy ≤ y := by
    rintro _ ⟨a,ha,rfl⟩
    have h := P.gibbs (ε:=0) a (fun x => by rw [ha,add_zero])
    linarith
  obtain ⟨a,ha,_⟩ := P.code_close zero_lt_one
  refine le_antisymm (le_csInf ⟨_,a,ha,rfl⟩ hl) ?_
  refine P.dual_entropy fun b hb => ?_
  have h := csInf_le (s:=S) ⟨_,hl⟩ (show -P.expected b ∈ S from ⟨_,hb,rfl⟩)
  change P.expected b + sInf S ≤ 0
  linarith

end
end Rigidity
