import TightCount
namespace TripleCount.Endpoint
open Filter Real TripleBend
noncomputable section
variable {v A : ℝ}

theorem tightLog (h : RootRate v) (ha : 1 < A) :
    ∃ C : ℝ, ∀ᶠ x : ℝ in atTop, count A x ≤
      exp (target v x + 14 * log (log (time x)) + C) := by
  obtain ⟨C,cut⟩ := preciseInteger h ha
  have f : Tendsto (fun x : ℝ => ⌊x⌋₊) atTop atTop := tendsto_nat_floor_atTop
  refine ⟨loss v + C,?_⟩
  filter_upwards [f.eventually cut,f.eventually (lLimit.eventually (eventually_gt_atTop 0)),
    floorCost h] with x b p u
  refine b.trans (exp_le_exp.mpr ?_)
  have q := log_le_log (show 0 < L ⌊x⌋₊ from p) u.1
  linarith only [q,(abs_le.mp u.2).1]

/-- One-sided refinement. The fixed power 14 records losses of the
current proof. No optimality or matching lower factor is claimed. -/
theorem polylogUpper (h : RootRate v) (ha : 1 < A) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ x : ℝ in atTop,
      count A x ≤ D * (log (log (log x)))^14 *
        (x / (log x)^(leadingCost v) *
          exp (-airyCost v * (log (log x))^((1:ℝ)/3)) / (log (log x))^(polynomial v)) := by
  obtain ⟨C,p⟩ := tightLog h ha
  refine ⟨exp C,exp_pos _,?_⟩
  filter_upwards [p,valueEq v 0,logsTop.eventually (eventually_gt_atTop 0)] with x q e g
  apply q.trans_eq
  rw [zero_mul,add_zero,value,sub_zero] at e
  change _ = exp C * (log (time x))^14 * (x / (log x)^(leadingCost v) *
    exp (-airyCost v * (time x)^((1:ℝ)/3)) / (time x)^(polynomial v))
  rw [e,exp_add,exp_add]
  have j : exp (14*log (log (time x))) = (log (time x))^14 := by
    simpa only [Nat.cast_ofNat,exp_log g] using exp_nat_mul (log (log (time x))) 14
  rw [j];ring

theorem uniformPolylog {a : ℝ} (ha : 1 < a) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ x : ℝ in atTop, ∀ A ≥ a,
      count A x ≤ D * (log (log (log x)))^14 *
        (x / (log x)^(leadingCost root) *
          exp (-airyCost root * (log (log x))^((1:ℝ)/3)) / (log (log x))^(polynomial root)) := by
  obtain ⟨D,d,b⟩ := polylogUpper rootSpec ha
  exact ⟨D,d,b.mono fun x t _ r => (fewer r x).trans t⟩

end
end TripleCount.Endpoint
#print axioms TripleCount.Endpoint.polylogUpper
#print axioms TripleCount.Endpoint.uniformPolylog
