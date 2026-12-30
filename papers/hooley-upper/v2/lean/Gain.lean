import Pay
import GridReduction
open Real MeasureTheory StickFour Peaks Set Filter Topology PeakUpper
noncomputable section
namespace Dual

theorem gain (hi : Integrable (fun ω => mass ω ^ 2) sticks) :
    (1 + (1.262^2-1)*0.19314)*moment ≤ ∫ ω, mass ω ^ 2 ∂sticks := by
  let f := restrictMax (Ioi (1/2)) pay
  have i := (pay_safe.restrict (measurableSet_Ioi (a:=(1/2:ℝ)))).integrable (s:=1) (by norm_num)
  have k : (∫ ω, Hooley.maximum ω ^ 2 + (1.262^2-1)*f (state 1 ω) ∂sticks) ≤
      ∫ ω, mass ω ^ 2 ∂sticks := by
    refine integral_mono_ae (Hooley.distribution.1.add (i.const_mul _)) hi ?_
    filter_upwards [domination,peak_bound,state_box (s:=1) (by norm_num)] with ω d b h
    have e : (state 1 ω).2 = form ω := by
      ext x
      simp [state_eval,form]
      rfl
    have he : peak (state 1 ω).2 = Hooley.maximum ω := by simpa using h.2.2
    unfold f restrictMax pay
    by_cases m : (state 1 ω).1 ∈ Ioi (1/2:ℝ)
    · rw [indicator_of_mem m]
      by_cases g : state 1 ω ∈ good
      · rw [indicator_of_mem g,peakSq,he]
        obtain ⟨y,hy⟩ := g
        rw [he,e] at hy
        have a := hy.le.trans (d _ _)
        have n := h.1.to_peak.nn
        rw [he] at n
        linarith only [pow_le_pow_left₀ (by positivity) a 2]
      · simpa [indicator_of_notMem g] using b
    · rw [indicator_of_notMem m,mul_zero,add_zero]; exact b
  rw [integral_add Hooley.distribution.1 (i.const_mul _),integral_const_mul] at k
  have r : (∫ ω, f (state 1 ω) ∂sticks) = (log 2 - 1/2)*moment := by
    simpa only [Peaks.charge,one_pow,one_mul] using reward
  rw [r] at k
  change moment + _ ≤ _ at k
  linarith only [k,mul_le_mul_of_nonneg_right log_two_gt_d9.le moment_nn,moment_nn]

theorem transfer (hi : Integrable (fun ω => mass ω ^ 2) sticks)
    (h : (∫ ω, mass ω ^ 2 ∂sticks) * π^2 ≤ 12*(10.155731+9/100)) :
    ∃ c : ℝ, c < 1.133 ∧ ∀ w : ℝ, 0 < w → Tendsto (fun x : ℝ =>
      (∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
        (⨆ a : ℝ, (↑(n.divisors.filter fun d : ℕ =>
          Real.log d ∈ Set.Ioc a (a + w)).card : ℝ)) ^ 2) /
            (x * Real.log x)) atTop (𝓝 (w ^ 2 * c)) := by
  refine ⟨_,?_,Hooley.distribution.2.2⟩
  apply (div_lt_iff₀ (by positivity : 0 < π^2)).2
  apply lt_of_mul_lt_mul_right _ (by positivity : 0 ≤ π^2)
  have hp : (3.14159:ℝ)^4 ≤ π^4 :=
    pow_le_pow_left₀ (by norm_num) (by linarith [pi_gt_d20]) _
  have k := mul_le_mul_of_nonneg_right (gain hi) (sq_nonneg π)
  unfold moment at k
  linarith only [hp,h,k]

#print axioms transfer
end Dual
