import CapCover
namespace CapHistory
open MeasureTheory Real Set StefGeom PDF
noncomputable section

/-- The probability mass used by the clock is for an absolute value,
although the stoppage argument uses signed marks. -/
lemma quadCDF {x b : ℝ} (hx : 0 < x) (hb : 0 ≤ b) :
    (∫ y in Icc (-b) b, density x y) = PowerBoxes.CDF (b/x) := by
  let f := fun y : ℝ => 3/(4*x)*(y-y^3/(3*x^2))
  have df (y : ℝ) : HasDerivAt f (density x y) y := by
    have e := ((hasDerivAt_id' y).sub
      ((hasDerivAt_pow 3 y).div_const (3*x^2))).const_mul (3/(4*x))
    unfold f density
    convert e using 1
    norm_num
    field_simp
    simp
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le (by linarith : -b ≤ b),
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => df y)
      (Continuous.intervalIntegrable (by unfold density; fun_prop) _ _)]
  unfold f PowerBoxes.CDF
  field_simp
  ring

def withinLabel (x y : ℝ) := if |y| ≤ x then (1:ℝ) else 0

lemma withinPay (x : ℝ) : Pay (withinLabel x) := by
  apply Pay.unit
  · exact Measurable.ite (measurableSet_le (show Measurable (fun y : ℝ => |y|) by fun_prop) measurable_const)
      measurable_const measurable_const
  intro y
  unfold withinLabel
  split <;> simp

lemma withinMass (u : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    (∫ y, withinLabel x y ∂(marks u).law) = PowerBoxes.mark x u := by
  rw [PDF.eval]
  have eq : (fun y => (marks u).f y * withinLabel x y) =
      (Icc (-min x (exp u)) (min x (exp u))).indicator (density (exp u)) := by
    funext y
    simp only [marks,mark,withinLabel,indicator,mem_Icc,← abs_le]
    simp only [le_min_iff]
    split_ifs <;> simp <;> grind
  rw [eq,integral_indicator measurableSet_Icc,quadCDF (exp_pos u) (le_min hx (exp_pos _).le)]
  unfold PowerBoxes.mark
  rw [← min_div_div_right (exp_pos u).le,div_self (exp_pos _).ne',div_eq_mul_inv,exp_neg]

def inLabel (a b y : ℝ) := if |y| ∈ Ioc a b then (1:ℝ) else 0

lemma inPay (a b : ℝ) : Pay (inLabel a b) := by
  apply Pay.unit
  · exact Measurable.ite ((show Measurable (fun y : ℝ => |y|) by fun_prop) measurableSet_Ioc) measurable_const measurable_const
  intro y
  unfold inLabel
  split <;> simp

theorem labelMass (u : ℝ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    (∫ y, inLabel a b y ∂(marks u).law) = PowerBoxes.mark b u - PowerBoxes.mark a u := by
  have eq : inLabel a b = fun y => withinLabel b y - withinLabel a y := by
    funext y
    simp only [inLabel,withinLabel,mem_Ioc]
    split_ifs <;> norm_num <;> grind
  rw [eq,integral_sub ((withinPay b).int _) ((withinPay a).int _),
    withinMass u (ha.trans hab),withinMass u ha]
end
end CapHistory
#print axioms CapHistory.labelMass
