import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Two entire real solutions of y''=x y, with the identity initial matrix. -/
noncomputable section
open Real Set
namespace AiryODE

def coeff (d : ℕ) : ℕ → ℝ
  | 0 => 1
  | n+1 => coeff d n / (↑(3*n+d+2 : ℕ) * ↑(3*n+d+3 : ℕ))

theorem coeff_pos (d n : ℕ) : 0 < coeff d n := by
  induction n with
  | zero => simp [coeff]
  | succ n ih =>
    rw [coeff]
    positivity

theorem coeff_bound (d n : ℕ) : coeff d n ≤ 1 / (n.factorial : ℝ) := by
  induction n with
  | zero => simp [coeff]
  | succ n ih =>
    rw [coeff,Nat.factorial_succ,Nat.cast_mul, mul_comm (↑(n+1) : ℝ), ← div_div (1 : ℝ)]
    exact div_le_div₀ (by positivity) ih (by positivity) (by
      push_cast
      nlinarith [Nat.cast_nonneg (α := ℝ) n,Nat.cast_nonneg (α := ℝ) d])

def term (d n : ℕ) (x : ℝ) := coeff d n * x^(3*n+d)

def slope (d n : ℕ) (x : ℝ) :=
  (coeff d n / (↑(3*n+d+2 : ℕ) : ℝ)) * x^(3*n+d+2)

theorem dterm (d n : ℕ) (x : ℝ) :
    HasDerivAt (term d (n+1)) (slope d n x) x := by
  have eq : 3*(n+1)+d = 3*n+d+3 := by omega
  unfold term slope
  rw [eq,coeff]
  convert ((hasDerivAt_id' x).pow (3*n+d+3)).const_mul
    (coeff d n / (↑(3*n+d+2 : ℕ) * ↑(3*n+d+3 : ℕ))) using 1
  simp only [show 3*n+d+3-1=3*n+d+2 by omega, mul_one]
  field_simp

theorem dslope (d n : ℕ) (x : ℝ) :
    HasDerivAt (slope d n) (x * term d n x) x := by
  unfold slope term
  convert ((hasDerivAt_id' x).pow (3*n+d+2)).const_mul
    (coeff d n / (↑(3*n+d+2 : ℕ) : ℝ)) using 1
  simp only [show 3*n+d+2-1=3*n+d+1 by omega, mul_one]
  rw [pow_succ x (3*n+d)]
  field_simp

theorem summableTerm (d : ℕ) (x : ℝ) : Summable (fun n => term d n x) := by
  apply Summable.of_norm_bounded ((Real.summable_pow_div_factorial (|x|^3)).mul_right (|x|^d))
  intro n
  simp only [term,Real.norm_eq_abs,abs_mul,abs_pow,abs_of_pos (coeff_pos d n),
    pow_add,pow_mul]
  have h := mul_le_mul_of_nonneg_right (coeff_bound d n)
    (show 0 ≤ (|x|^3)^n*|x|^d by positivity)
  exact h.trans (le_of_eq (by ring))

theorem slopeBound (d n : ℕ) {x R : ℝ} (hx : |x| ≤ R) :
    ‖slope d n x‖ ≤ term d n R * R^2 := by
  have h := coeff_pos d n
  have hR : 0 ≤ R := (abs_nonneg _).trans hx
  simp only [slope, Real.norm_eq_abs, abs_mul, abs_pow,
    abs_of_pos (show (0:ℝ) < coeff d n / ↑(3*n+d+2 : ℕ) by positivity)]
  have a : coeff d n / (↑(3*n+d+2 : ℕ) : ℝ) ≤ coeff d n :=
    div_le_self h.le (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) (3*n+d)])
  refine (mul_le_mul a (pow_le_pow_left₀ (abs_nonneg _) hx _) (by positivity) h.le).trans ?_
  unfold term
  rw [pow_add R (3*n+d) 2,mul_assoc]

theorem summableSlope (d : ℕ) (x : ℝ) : Summable (fun n => slope d n x) :=
  Summable.of_norm_bounded ((summableTerm d |x|).mul_right (|x|^2))
    (fun n => slopeBound d n le_rfl)

def sol (d : ℕ) (x : ℝ) := ∑' n, term d n x
def vel (d : ℕ) (x : ℝ) := (d : ℝ) + ∑' n, slope d n x

theorem sol_split (d : ℕ) (x : ℝ) :
    sol d x = x^d + ∑' n, term d (n+1) x := by
  rw [sol, (summableTerm d x).tsum_eq_zero_add]
  simp [term, coeff]

theorem dsol (d : ℕ) (hd : d ≤ 1) (x : ℝ) : HasDerivAt (sol d) (vel d x) x := by
  let R := |x|+1
  have hx : x ∈ Ioo (-R) R := abs_lt.mp (by unfold R; linarith)
  have h : HasDerivAt (fun y => y^d) (d : ℝ) x := by
    rcases (show d = 0 ∨ d = 1 by omega) with rfl | rfl
    · simpa using (hasDerivAt_const x (1 : ℝ))
    · simpa using (hasDerivAt_id' x)
  rw [show sol d = fun y => y^d + ∑' n, term d (n+1) y from funext (sol_split d)]
  exact h.add (hasDerivAt_tsum_of_isPreconnected
    ((summableTerm d R).mul_right (R^2)) isOpen_Ioo isPreconnected_Ioo
    (g := fun n => term d (n+1)) (g' := slope d)
    (fun n y _ => dterm d n y) (fun n _ hy => slopeBound d n (abs_lt.mpr hy).le)
    hx ((summable_nat_add_iff 1).mpr (summableTerm d x)) hx)

theorem dvel (d : ℕ) (x : ℝ) : HasDerivAt (vel d) (x * sol d x) x := by
  let R := |x|+1
  have hx : x ∈ Ioo (-R) R := abs_lt.mp (by unfold R; linarith)
  have hr : 0 ≤ R := (abs_nonneg _).trans (abs_lt.mpr hx).le
  have hd : ∀ n y, y ∈ Ioo (-R) R → ‖y * term d n y‖ ≤ R * term d n R := by
    intro n y hy
    have e := (abs_lt.mpr hy).le
    simp only [Real.norm_eq_abs, abs_mul, term, abs_mul, abs_pow, abs_of_pos (coeff_pos d n)]
    exact mul_le_mul e (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg y) e _)
      (coeff_pos d n).le) (by have := coeff_pos d n; positivity) hr
  unfold vel sol
  rw [← tsum_mul_left]
  exact (hasDerivAt_tsum_of_isPreconnected
    ((summableTerm d R).mul_left R) isOpen_Ioo isPreconnected_Ioo (g := slope d)
    (g' := fun n y => y * term d n y) (fun n y _ => dslope d n y)
    hd hx (summableSlope d x) hx).const_add _

theorem sol_zero (d : ℕ) : sol d 0 = 0^d := by
  rw [sol_split]
  have h (n : ℕ) : term d (n+1) 0 = 0 := by
    simp [term,zero_pow (show 3*(n+1)+d ≠ 0 by omega)]
  simp [h]

theorem vel_zero (d : ℕ) : vel d 0 = d := by simp [vel,slope]

theorem sol_lower (d : ℕ) {x : ℝ} (hx : 0 ≤ x) : x^d ≤ sol d x := by
  rw [sol_split]
  exact le_add_of_nonneg_right (tsum_nonneg fun n =>
    mul_nonneg (coeff_pos _ _).le (pow_nonneg hx _))

theorem vel_lower (d : ℕ) {x : ℝ} (hx : 0 ≤ x) : (d:ℝ) ≤ vel d x := by
  apply le_add_of_nonneg_right
  exact tsum_nonneg fun n => mul_nonneg (div_nonneg (coeff_pos _ _).le (by positivity))
    (pow_nonneg hx _)

#print axioms dsol
#print axioms dvel
#print axioms sol_lower
#print axioms vel_lower
end AiryODE
