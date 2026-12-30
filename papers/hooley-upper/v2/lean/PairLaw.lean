import Covariance
import Peel

/-! Joint second moment of two scores of the same stick-breaking density,
including the diagonal, without assuming a Dirichlet marking theorem. -/
noncomputable section
open MeasureTheory Set StickFour
namespace Peaks

def cross (x y : ℝ) (z : State) := z.2 x * z.2 y

lemma cross_charge {s : ℝ} (hs : 0 < s) (x y : ℝ) :
    charge s (cross x y) = s*cov (x/s) (y/s) := by
  unfold charge cross
  rw [scaled_cov]
  field_simp

lemma cross_put {s : ℝ} (hs : 0 < s) (p x y : ℝ) :
    4*charge s (fun z => cross x y (put p z)) =
    s * (cov (x/s) (y/s) + cov ((x-p)/s) ((y-p)/s) +
      (cov (x/s) ((y-p)/s) + cov ((x-p)/s) (y/s))) := by
  let D (u v : ℝ) (ω : Path) := (state s ω).2 u * (state s ω).2 v
  have hD (u v : ℝ) : Integrable (D u v) sticks := scaled_int u v
  have e (ω : Path) : cross x y (put p (state s ω)) =
      (D x y ω + D (x-p) (y-p) ω + (D x (y-p) ω + D (x-p) y ω))/4 := by
    change shift p _ x * shift p _ y = _
    rw [shift_eval,shift_eval]
    unfold D
    ring
  unfold charge
  simp_rw [e]
  rw [integral_div,integral_add (intAdd (hD _ _) (hD _ _)) (intAdd (hD _ _) (hD _ _)),
    integral_add (hD _ _) (hD _ _),integral_add (hD _ _) (hD _ _)]
  simp only [D,scaled_cov]
  field_simp

lemma cov_fixed : fixed cov := by
  intro x _ y _
  have hm : Measurable (cross x y) :=
    ((ContinuousMap.measurable_eval x).comp measurable_snd).mul
      ((ContinuousMap.measurable_eval y).comp measurable_snd)
  have e := first_peel zero_lt_one hm (scaled_int x y)
  rw [cross_charge zero_lt_one,one_mul,div_one,div_one,div_one,← integral_const_mul] at e
  rw [e]
  refine setIntegral_congr_fun measurableSet_Ioo (fun p hp => ?_)
  exact (cross_put (sub_pos.mpr hp.2) p x y).symm

theorem two_sample (x y : ℝ) :
    (∫ ω, Hooley.densityAt ω x * Hooley.densityAt ω y ∂sticks) =
      6 * max 0 (min (min x y) (min (1-x) (1-y))) :=
  kernel_unique cov_board cov_fixed cov_mass x y

theorem kernel_value {s : ℝ} (hs : 0 < s) (x y : ℝ) :
    charge s (cross x y) = roof s x y := by
  rw [cross_charge hs,kernel_unique cov_board cov_fixed cov_mass,roof_mul hs]

theorem mean_center : (∫ ω, Hooley.densityAt ω (1/2)^2 ∂sticks) = 3 := by
  simp_rw [sq]
  rw [two_sample]
  norm_num

#print axioms two_sample
#print axioms mean_center
end Peaks
