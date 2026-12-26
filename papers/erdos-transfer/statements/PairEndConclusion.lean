import PairEndLog
import PairEndCutoff
import PairEndExceptions
import PairWaitingSigned
import PairWaitingDensity
import PairWaitingInterval
import FirstWeightsConclusion
import PairSeriesInitial

/-! Final links between the waiting, omission and full comparison proofs.
Each numerical constant in these assertions is exact. No empirical table
is used by the argument. -/
namespace PairEnd
open Filter PrefixStatement PairWaiting FirstCurveStatement
open FirstWeightsStatement
open scoped Topology
noncomputable section

/-- The same sequence of waiting probabilities controls the limiting
range at one omission and the failure count allowing exponent zero. -/
theorem waiting_limits :
    weights wait ∧ ∃ b : ℝ,
      HasSum (fun j : ℕ => wait (j+1)/(2:ℝ)^(j+1)) b ∧
      (let g := firstN (noOmission 0)
       let c := (2*b + (1-8/Real.pi^2))/3
       liminf g atTop = b ∧ limsup g atTop = c ∧
       ∀ x, cluster g x ↔ b ≤ x ∧ x ≤ c) := by
  obtain ⟨D,_,b,ok,_,_,_,_,series,_,endpoints⟩ := FirstWeightsStatement.result.2
  have e := PairWaiting.identical ok
  rw [← e]
  exact ⟨ok,b,series,endpoints⟩

/-- The three directions one can use without knowing whether the
one-power threshold is positive. -/
theorem result :
    Probes.statement ∧
    (∀ a : ℝ, a < ShiftGap.Envelope.θ →
      ExceptionQuestion.atMost (Probe.total (SlopeStatement.deficit a)) (5/8)) ∧
    (FullStatement.finiteMass ↔ accurate (5/8)) :=
  ⟨Probes.result,simultaneous,cutoff⟩

#print axioms waiting_limits
#print axioms result
end
end PairEnd
