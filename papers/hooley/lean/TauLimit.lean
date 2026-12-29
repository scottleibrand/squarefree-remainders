import TauSum
import TauResidue

open Finset Filter Topology
open scoped ArithmeticFunction.Moebius
noncomputable section
namespace DivisorMean

/-- Asymptotic for the unweighted sum of the squares of divisor counts.
    The fourfold leading term contributes 1/6 and the Möbius sum 6/π². -/
theorem tau_square_real :
    Tendsto (fun x : ℝ =>
      (∑ n ∈ Icc 1 ⌊x⌋₊, (n.divisors.card : ℝ)^2) / (x*(Real.log x)^3))
      atTop (𝓝 (1/Real.pi^2)) := by
  have dom : ∀ᶠ x : ℝ in atTop, ∀ d, ‖normalizedBlock x d‖ ≤ 15 * (1/(d:ℝ)^2) := by
    filter_upwards [eventually_ge_atTop (1:ℝ),
      Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1:ℝ))] with x hx hl
    exact normalized_dom hx hl
  have h := tendsto_tsum_of_dominated_convergence
    (f:=normalizedBlock) (g:=fun d : ℕ => (μ d : ℝ)/(d:ℝ)^2 / 6)
    (hasSum_zeta_two.summable.mul_left 15) normalized_limit dom
  rw [tsum_div_const,moebius_two,show 6/Real.pi^2/6 = 1/Real.pi^2 by ring] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop (0:ℝ)] with x hx
  dsimp only [normalizedBlock]
  rw [tsum_div_const, tau_sum x hx]

theorem tau_square_limit :
    Tendsto (fun x : ℕ =>
      (∑ n ∈ Icc 1 x, (n.divisors.card : ℝ)^2) / ((x:ℝ)*(Real.log x)^3))
      atTop (𝓝 (1/Real.pi^2)) := by
  simpa only [Function.comp_def,Nat.floor_natCast] using
    tau_square_real.comp (tendsto_natCast_atTop_atTop (R:=ℝ))

theorem tau_square_bounds :
    ∀ᶠ x : ℕ in atTop,
       1/(2*Real.pi^2) * ((x:ℝ)*(Real.log x)^3) ≤
          ∑ n ∈ Icc 1 x, (n.divisors.card : ℝ)^2 ∧
       (∑ n ∈ Icc 1 x, (n.divisors.card : ℝ)^2) ≤
          2/Real.pi^2 * ((x:ℝ)*(Real.log x)^3) := by
  have pos : 0 < 1/Real.pi^2 := by positivity
  have low : 1/(2*Real.pi^2) < 1/Real.pi^2 := by
    rw [show 1/(2*Real.pi^2) = (1/Real.pi^2)/2 by ring]
    linarith
  have high : 1/Real.pi^2 < 2/Real.pi^2 :=
    div_lt_div_of_pos_right (by norm_num) (by positivity)
  filter_upwards [tau_square_limit.eventually (Ioo_mem_nhds low high),eventually_gt_atTop 1]
    with x hx h1
  have hx' : 1 < (x:ℝ) := by exact_mod_cast h1
  have l := Real.log_pos hx'
  have y : 0 < (x:ℝ)*(Real.log x)^3 := by positivity
  exact ⟨(le_div_iff₀ y).mp hx.1.le,(div_le_iff₀ y).mp hx.2.le⟩

#print axioms tau_square_real
#print axioms tau_square_limit
#print axioms tau_square_bounds

end DivisorMean
