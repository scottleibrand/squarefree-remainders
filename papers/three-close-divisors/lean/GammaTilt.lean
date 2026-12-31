import GammaLaplace
namespace Tangent
open MeasureTheory Real Set
noncomputable section
variable {v η s d : ℝ}

lemma centeredShift (hv : 1/2 ≤ v) (hd : |d| ≤ 1/4) :
    log (v/(v+d)) + d/v ≤ 8*d^2 := by
  have a : (0:ℝ) < v := by linarith
  have j := abs_le.mp hd
  have r : 1/4 ≤ v+d := by linarith
  have k : 0 < v+d := by linarith
  refine (add_le_add_left (log_le_sub_one_of_pos
    (show 0 < v/(v+d) by positivity)) (d/v)).trans ?_
  rw [show v/(v+d)-1+d/v=d^2/(v*(v+d)) by field_simp;ring]
  rw [div_le_iff₀ (by positivity)]
  have g := mul_le_mul hv r (by norm_num) a.le
  linarith only [mul_le_mul_of_nonneg_left g (sq_nonneg d)]

lemma terminalShift (hv : 1/2 ≤ v) (hd : |d| = s) (hs : s ≤ 1/4) (hz : s ≤ η/2)
    (T x y Q : ℝ) (hq : 0 ≤ Q) (e : d*(x+Q/v-T)=s*|x+Q/v-T|) :
    Q*log (v/(v+d)) + d*(y-x) - η*|y-T| ≤
      8*Q*s^2 - s*|x+Q/v-T| + -(η/2)*|y-T| := by
  have a := centeredShift hv (le_of_eq_of_le hd hs)
  rw [show d^2=s^2 by rw [← hd,sq_abs]] at a
  have o := (le_abs_self (d*(y-T))).trans_eq (abs_mul d (y-T))
  rw [hd] at o
  have h := o.trans (mul_le_mul_of_nonneg_right hz (abs_nonneg _))
  rw [←e]
  have u : d*(Q/v) = Q*(d/v) := by ring
  linarith only [mul_le_mul_of_nonneg_left a hq,h,u]

def tiltEnvelope (v η s T x : ℝ) (Q : ℕ) :=
  (2 / √(Q:ℝ)) * exp (8*Q*s^2 - s * |x+Q/v-T|) * (4/η)

lemma tiltIdentity (hv : 0 < v) (hr : 0 < v+d) (n : ℕ) (η T x y : ℝ) :
    (v^(n+1)*exp (v*x)) *
      ((y-x)^n / (Nat.factorial n : ℝ) * exp (-v*y-η*|y-T|)) =
    ((v+d)^(n+1)*((y-x)^n / (Nat.factorial n : ℝ))*exp (-(v+d)*(y-x))) *
      exp (((n+1:ℕ):ℝ)*log (v/(v+d)) + d*(y-x)-η*|y-T|) := by
  rw [show ((n+1:ℕ):ℝ)*log (v/(v+d)) + d*(y-x)-η*|y-T| =
      ((n+1:ℕ):ℝ)*log (v/(v+d)) + (d*(y-x)-η*|y-T|) by ring,
    exp_add (((n+1:ℕ):ℝ)*log (v/(v+d))),exp_nat_mul,exp_log (by positivity),div_pow]
  have a : exp (v*x)*exp (-v*y-η*|y-T|) =
      exp (-(v+d)*(y-x))*exp (d*(y-x)-η*|y-T|) := by
    rw [←exp_add,←exp_add]
    congr 1;ring
  rw [mul_mul_mul_comm,a]
  field_simp
end
end Tangent
#print axioms Tangent.terminalShift
