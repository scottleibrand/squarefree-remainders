import PrimeNumberTheoremAnd.StrongPNT
import Mathlib.NumberTheory.Chebyshev

/- Uniform error for the short prime cells. L = log T. -/
namespace TripleCount
open Real Filter Chebyshev
noncomputable section

theorem thetaError : ∀ᶠ L : ℝ in atTop, ∀ y : ℝ, L^4 ≤ y →
    |theta (exp y) - exp y| ≤ exp y * (2 * exp (-8*L)) := by
  obtain ⟨c,hc,h⟩ := StrongPNT
  obtain ⟨K,hK,b⟩ := h.exists_pos
  obtain ⟨R,hR⟩ := eventually_atTop.1 b.bound
  filter_upwards [eventually_ge_atTop 128, eventually_ge_atTop R,
    eventually_ge_atTop K, eventually_ge_atTop (9/c)] with L hl lr lk lc
  intro y hy
  have ll : L*L ≤ y := by nlinarith [sq_nonneg (L^2-1),sq_nonneg (L-1)]
  have pl : 0 < L := by linarith
  have yl : 128*L ≤ y := by nlinarith
  have py : 0 < y := by nlinarith
  have hxy : R ≤ exp y := by linarith [add_one_le_exp y]
  have err : |psi (exp y) - exp y| ≤ K * (exp y * exp (-c * √y)) := by
    have w := hR _ hxy
    simpa only [Pi.sub_apply,id_eq,Real.norm_eq_abs,log_exp,← sqrt_eq_rpow,
      abs_of_pos (mul_pos (exp_pos _) (exp_pos _))] using w
  have slope : 9*L ≤ c * √y := by
    have cl := (div_le_iff₀ hc).mp lc
    have sl : L^2 ≤ √y := by nlinarith [sq_sqrt py.le,sqrt_nonneg y,sq_nonneg L]
    nlinarith [mul_le_mul_of_nonneg_left sl hc.le,mul_le_mul_of_nonneg_right cl pl.le]
  have e1 : |psi (exp y) - exp y| ≤ exp y * exp (-8*L) := by
    refine err.trans ?_
    calc
      _ ≤ exp L * (exp y * exp (-c * √y)) :=
        mul_le_mul_of_nonneg_right (by linarith [add_one_le_exp L]) (by positivity)
      _ ≤ _ := by rw [mul_left_comm,← exp_add]; gcongr; linarith
  have linear : 2*y ≤ exp (y/4) := by
    rw [show y/4 = y/8 + y/8 by ring, exp_add]
    have w := mul_self_le_mul_self (by positivity : 0 ≤ y/8 + 1) (add_one_le_exp (y/8))
    nlinarith [mul_nonneg py.le (show 0 ≤ y-128 by linarith)]
  have e2 : |psi (exp y) - theta (exp y)| ≤ exp y * exp (-8*L) := by
    have q := abs_psi_sub_theta_le_sqrt_mul_log (one_le_exp_iff.mpr py.le)
    rw [log_exp, sqrt_eq_rpow, ← exp_mul] at q
    apply q.trans
    rw [mul_right_comm]
    refine (mul_le_mul_of_nonneg_right linear (exp_pos _).le).trans ?_
    rw [← exp_add, ← exp_add,exp_le_exp]
    linarith
  rw [show theta (exp y) - exp y = (psi (exp y) - exp y) - (psi (exp y) - theta (exp y)) by ring]
  exact (abs_sub _ _).trans (by linarith)
end
end TripleCount
#print axioms TripleCount.thetaError
