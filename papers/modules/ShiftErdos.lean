import ShiftRate
import TripleResidual
import EnvelopeRate

/-! Sharp threshold for the proportion of legal successes at
the three-witness exponent. The boundary value itself is left open. -/
namespace ShiftGap.Orders.Full
open Finset Real Rankin Branch PairBound
open scoped Classical
noncomputable section

variable {ε η : ℝ}

/-- Unconditional, testing against non-Wieferich primes only. -/
theorem ordinary (he : 0 < ε) (gap : η < 6403/9600) :
    globalCount (fun n => ((passes nonW (length n) n).card:ℝ) ≤
      (length n:ℝ)*η) (423/709+ε) := by
  have c := Rankin.Full.margin_count he (by linarith : η < 1-3197/9600)
    (local_margin nonW _)
  exact c.mono (fun n h => ⟨nonW_bound _ _ _,h⟩)

/-- Unconditional on the complement of the local obstruction. -/
theorem except_spike (he : 0 < ε) (gap : η < 1/3200) :
    globalCount (fun n => Odd n ∧ ¬spike n ∧
      ((successes n).card:ℝ) ≤ (length n:ℝ)*η) (423/709+ε) := by
  have c := Rankin.Full.margin_count he (by linarith : η < 1-3199/3200)
    (local_margin allPrimes _)
  refine c.mono ?_
  rintro n ⟨odd,no,h⟩
  exact ⟨nospike no,by rw [pass_eq odd];exact h⟩

theorem via_orders (he : 0 < ε) (gap : η < 1/3200) (hyp : WieferichBound) :
    globalCount (fewPowers η) (423/709+ε) := by
  refine (except_spike he gap).mono ?_
  rintro n ⟨odd,h⟩
  refine ⟨odd,?_,h⟩
  rintro ⟨s,hs,_,lt⟩
  exact lt.not_ge (hyp s (fun q hq => ⟨(hs q hq).1,(hs q hq).2.1⟩))

/-- There is no dependence of the threshold on ε. The formulation
also makes sense when the infimum θ vanishes. -/
theorem below (he : 0 < ε) (gap : η < Envelope.θ) :
    globalCount (fewPowers η) (423/709+ε) := by
  obtain ⟨γ,gt,lt⟩ := exists_between gap
  have c := Rankin.Full.margin_count he gt (envelope_margin lt)
  refine c.mono ?_
  rintro n ⟨odd,h⟩
  exact ⟨trivial,by rw [pass_eq odd];exact h⟩

theorem threshold :
    (∀ η ε : ℝ, η < Envelope.θ → 0 < ε → globalCount (fewPowers η) (423/709+ε)) ∧
    (∀ η : ℝ, Envelope.θ < η → ∃ D a : ℕ, 0 < D ∧ ∀ᶠ n : ℕ in Filter.atTop,
      n ≡ a [MOD D] → fewPowers η n) :=
  ⟨fun _ _ gap he => below he gap,fun _ gt => Envelope.above_threshold gt⟩

end
end ShiftGap.Orders.Full
