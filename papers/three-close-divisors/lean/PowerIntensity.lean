import PowerBoxes
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

namespace PowerBoxes
open Real MeasureTheory Set
noncomputable section
def CDF (z : ℝ) := 3*z/2-z^3/2
def B (z : ℝ) := 3*z/2-z^3/6
def mark (y u : ℝ) := CDF (min (y*exp (-u)) 1)
def mass (t L y : ℝ) := ∫ u in log t..log L, mark y u

theorem markInt (y a b : ℝ) : IntervalIntegrable (mark y) volume a b := by
  apply Continuous.intervalIntegrable
  unfold mark CDF
  fun_prop

theorem monoMass {t L x y : ℝ} (ht : 0 < t) (hL : t ≤ L) (hx : 0 ≤ x) (h : x ≤ y) :
    mass t L x ≤ mass t L y := by
  apply intervalIntegral.integral_mono_on (log_le_log ht hL) (markInt ..) (markInt ..)
  intro u _
  let a := min (x*exp (-u)) 1
  let b := min (y*exp (-u)) 1
  have ha : 0 ≤ a := le_min (by positivity) zero_le_one
  have ab : a ≤ b := min_le_min_right _ (mul_le_mul_of_nonneg_right h (exp_pos _).le)
  have bb : b ≤ 1 := min_le_right _ _
  have am := ab.trans bb
  have hb := ha.trans ab
  have w : 0 ≤ 3-a^2-a*b-b^2 := by nlinarith [mul_le_mul am bb hb zero_le_one]
  change CDF a ≤ CDF b
  unfold CDF
  nlinarith only [mul_nonneg (sub_nonneg.mpr ab) w]

theorem after {y r L : ℝ} (hy : 0 < y) (h : y ≤ r) (hl : r ≤ L) :
    mass r L y = B (y/r) - B (y/L) := by
  have hr := hy.trans_le h
  have hp := hr.trans_le hl
  have key : mass r L y = (-B (y*exp (-log L))) - (-B (y*exp (-log r))) := by
    unfold mass
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun u => -B (y*exp (-u))) ?_ (markInt ..)
    intro u hu
    rw [uIcc_of_le (log_le_log hr hl)] at hu
    have bound : y*exp (-u) ≤ 1 := by
      rw [exp_neg, ← div_eq_mul_inv, div_le_one (exp_pos u)]
      exact h.trans ((exp_log hr) ▸ exp_le_exp.mpr hu.1 : r ≤ exp u)
    unfold mark
    rw [min_eq_left bound]
    have g := ((hasDerivAt_id' u).neg.exp).const_mul y
    unfold B CDF
    convert (((g.const_mul 3).div_const 2).sub (((g.mul g).mul g).div_const 6)).neg using 1
    · funext z
      simp only [Pi.neg_apply, Pi.mul_apply, Pi.sub_apply]
      ring
    · simp only [Pi.neg_apply, Pi.mul_apply]
      ring
  rw [key,exp_neg,exp_neg,exp_log hp,exp_log hr,← div_eq_mul_inv,← div_eq_mul_inv]
  ring

theorem evalMass {y t L : ℝ} (ht : 0 < t) (hL : t ≤ L) (hy : 0 < y) (hl : y ≤ L) :
    mass t L y = log y - log (min y t) + B (min y t/t) - B (y/L) := by
  rcases le_total y t with h|h
  · rw [min_eq_left h,after hy h hL]
    ring
  rw [min_eq_right h]
  have left : mass t y y = log y-log t := by
    unfold mass
    calc
      _ = ∫ _u in log t..log y, (1:ℝ) := by
        apply intervalIntegral.integral_congr
        intro u hu
        rw [uIcc_of_le (log_le_log ht h)] at hu
        have a : 1 ≤ y * exp (-u) := by
          rw [exp_neg, ← div_eq_mul_inv, one_le_div (exp_pos u)]
          exact (exp_le_exp.mpr hu.2).trans_eq (exp_log hy)
        unfold mark CDF
        rw [min_eq_right a]
        norm_num
      _ = _ := by simp
  have eq : mass t y y + mass y L y = mass t L y :=
    intervalIntegral.integral_add_adjacent_intervals (markInt ..) (markInt ..)
  rw [← eq,left,after hy le_rfl hl,div_self ht.ne',div_self hy.ne']
  ring

theorem monoB {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) (hy : y ≤ 1) : B x ≤ B y := by
  have w : 0 ≤ 9-x^2-x*y-y^2 := by
    have a := h.trans hy
    have b := hx.trans h
    nlinarith [mul_le_mul a hy b zero_le_one]
  unfold B
  nlinarith only [mul_nonneg (sub_nonneg.mpr h) w]

theorem residual {t L x y : ℝ} (ht : 0 < t) (hL : t ≤ L) (hx : 0 < x)
    (h : x ≤ y) (hy : y ≤ L) :
    log y - log x ≤ mass t L y - mass t L x + (deficit t L y - deficit t L x) := by
  have pl := ht.trans_le hL
  have b := monoB (div_nonneg (le_min hx.le ht.le) ht.le)
    (div_le_div_of_nonneg_right (min_le_min_right t h) ht.le)
    ((div_le_one ht).mpr (min_le_right y t))
  have c := pow_le_pow_left₀ (div_nonneg hx.le pl.le)
    (div_le_div_of_nonneg_right h pl.le) 3
  rw [evalMass ht hL (hx.trans_le h) hy, evalMass ht hL hx (h.trans hy)]
  unfold deficit
  unfold B at b ⊢
  simp only [div_eq_mul_inv, mul_inv_rev] at b c ⊢
  norm_num at b c ⊢
  linarith only [b,c]

theorem compare {t L : ℝ} (ht : 1 ≤ t) (hL : t ≤ L)
    (F G : Family) (P : Finset ℕ) (a b : ℕ → ℝ)
    (data : ∀ i ∈ P, 1 ≤ a i ∧ a i < b i ∧ b i ≤ L)
    (ord : ∀ i ∈ P, ∀ j ∈ P, i < j → b i ≤ a j)
    (sub : ∀ S ∈ G, S ⊆ P)
    (down : ∀ S ∈ F, ∀ R ⊆ S, R ∈ G) :
    total F (fun i => (b i-a i)/b i) ≤
      L * exp (3/2) * (exp (-(log L-log t)) *
        total G (fun i => mass t L (b i) - mass t L (a i))) := by
  refine charge ht hL F G P a b _ data ord sub down ?_ ?_
  · intro i hi
    obtain ⟨x,y,_⟩ := data i hi
    exact sub_nonneg.mpr (monoMass (by linarith) hL (by linarith) y.le)
  · intro i hi
    obtain ⟨x,y,z⟩ := data i hi
    exact residual (by linarith) hL (by linarith) y.le z
end
end PowerBoxes
#print axioms PowerBoxes.compare
