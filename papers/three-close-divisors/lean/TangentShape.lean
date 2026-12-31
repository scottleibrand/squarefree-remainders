import AiryClock
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
namespace Tangent
open Real MeasureTheory Set Filter
open scoped Topology
noncomputable section

def P (x : ℝ) := (1+x)*exp x
def Q (x : ℝ) := if x ≤ 1 then 1 else x * exp (1-x)

@[simp] lemma p0 : P 0 = 1 := by simp [P]
@[simp] lemma q0 : Q 0 = 1 := by simp [Q]

lemma pPos {x : ℝ} (hx : 0 ≤ x) : 0 < P x := by unfold P; positivity
lemma qPos (x : ℝ) : 0 < Q x := by
  unfold Q
  split
  · exact zero_lt_one
  next h => exact mul_pos (by linarith) (exp_pos _)

lemma pMono : MonotoneOn P (Ici 0) := by
  intro x hx y _ h
  exact mul_le_mul (by linarith : 1+x ≤ 1+y) (exp_le_exp.mpr h)
    (exp_pos _).le (by have k : 0 ≤ x := hx; linarith)

lemma qRatio {x y : ℝ} (h : x ≤ y) : exp (-(y-x)) * Q x ≤ Q y := by
  unfold Q
  split_ifs
  · simp [h]
  next a b =>
    rw [mul_one]
    exact (exp_le_exp.mpr (by linarith : -(y-x) ≤ 1-y)).trans
      (le_mul_of_one_le_left (exp_pos _).le (by linarith))
  next a b => linarith
  · rw [mul_left_comm,← exp_add,show -(y-x)+(1-x)=1-y by ring]
    exact mul_le_mul_of_nonneg_right h (exp_pos _).le

lemma qLe {x : ℝ} (hx : 0 ≤ x) : Q x ≤ (1+x)*exp (1-x) := by
  unfold Q
  split
  next h =>
    exact one_le_mul_of_one_le_of_one_le (by linarith) (one_le_exp_iff.mpr (by linarith))
  exact mul_le_mul_of_nonneg_right (by linarith) (exp_pos _).le

lemma pastInt (r a b : ℝ) : IntegrableOn (fun z => P (r*z)) (Ioc a b) :=
  (Continuous.intervalIntegrable (by unfold P;fun_prop) a b).1

lemma pastMass {r x : ℝ} (hr : 0 < r) (hx : 0 ≤ x) :
    (∫ y in Ioc 0 (x+r⁻¹), P (r*y)) = exp 1 / r * P (r*x) := by
  let f := fun y : ℝ => y * exp (r*y)
  have df (y : ℝ) : HasDerivAt f (P (r*y)) y := by
    have e := (hasDerivAt_id' y).mul (((hasDerivAt_id' y).const_mul r).exp)
    unfold f P
    convert e using 1
    simp
    ring
  rw [← intervalIntegral.integral_of_le (by positivity : 0 ≤ x+r⁻¹),
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => df y)
      (Continuous.intervalIntegrable (by unfold P;fun_prop) _ _)]
  unfold f P
  rw [mul_add,mul_inv_cancel₀ hr.ne',exp_add]
  field_simp
  ring

lemma tailHigh {r b : ℝ} (hr : 0 < r) (hb : 1 ≤ r*b) :
    (∫ x in Ioi b, Q (r*x)) = (1+r*b)*exp (1-r*b)/r := by
  let f := fun x : ℝ => -((1+r*x)*exp (1-r*x)/r)
  have df (x : ℝ) (h : x ∈ Ici b) : HasDerivAt f (Q (r*x)) x := by
    have m := mul_le_mul_of_nonneg_left (show b ≤ x from h) hr.le
    have eq : Q (r*x) = r*x*exp (1-r*x) := by
      unfold Q
      split
      · rw [show r*x=1 by linarith];simp
      rfl
    rw [eq]
    have z := (hasDerivAt_id' x).const_mul r
    have e := (((z.const_add 1).mul (z.const_sub 1).exp).div_const r).neg
    unfold f
    convert e using 1
    field_simp
    ring
  have h0 := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 0 r hr
  have h1 := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 r hr
  simp only [rpow_zero,rpow_one,one_mul] at h0 h1
  have ht : Tendsto f atTop (𝓝 0) := by
    have z := (((h0.add (h1.const_mul r)).const_mul (exp 1)).div_const r).neg
    simp only [mul_zero,add_zero,zero_div,neg_zero] at z
    apply z.congr'
    filter_upwards with x
    dsimp only [f]
    rw [sub_eq_add_neg,exp_add,neg_mul]
    ring
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' df (fun _ _ => (qPos _).le) ht]
  simp [f]

end
end Tangent
#print axioms Tangent.pastMass
#print axioms Tangent.tailHigh
