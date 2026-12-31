import TangentShape
namespace Tangent
open Real MeasureTheory Set
noncomputable section

lemma tailSplit {f : ℝ → ℝ} {a b : ℝ} (h : a ≤ b) (hf : IntegrableOn f (Ioi a)) :
    (∫ x in Ioi a, f x) = (∫ x in Ioc a b, f x) + ∫ x in Ioi b, f x := by
  rw [← Ioc_union_Ioi_eq_Ioi h] at hf ⊢
  rw [integrableOn_union] at hf
  exact setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi hf.1 hf.2

lemma tailLow {r b : ℝ} (hr : 0 < r) (hb : r*b ≤ 1) :
    (∫ x in Ioi b, Q (r*x)) = 3/r-b := by
  have e : r*r⁻¹=1 := mul_inv_cancel₀ hr.ne'
  have a : b ≤ r⁻¹ := le_of_mul_le_mul_left (hb.trans_eq e.symm) hr
  have lo : Set.EqOn (fun y => Q (r*y)) (fun _ => (1:ℝ)) (Ioc b r⁻¹) := by
    intro y hy
    exact ite_eq_left ((mul_le_mul_of_nonneg_left hy.2 hr.le).trans_eq e)
  have il : IntegrableOn (fun y => Q (r*y)) (Ioc b r⁻¹) :=
    (integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top : volume (Ioc b r⁻¹) ≠ ⊤)).congr_fun lo.symm measurableSet_Ioc
  have ih : IntegrableOn (fun y => Q (r*y)) (Ioi r⁻¹) := by
    by_contra h
    have z := tailHigh hr e.ge
    rw [integral_undef h,e] at z
    exact (show 0 < (1+1)*exp (1-1)/r by positivity).ne z
  rw [← Ioc_union_Ioi_eq_Ioi a,setIntegral_union (Ioc_disjoint_Ioi le_rfl)
    measurableSet_Ioi il ih,setIntegral_congr_fun measurableSet_Ioc lo,setIntegral_const,
    tailHigh hr e.ge,e,volume_real_Ioc,smul_eq_mul,max_eq_left (sub_nonneg.mpr a),sub_self,
    exp_zero]
  field_simp
  ring

lemma futureInt {r : ℝ} (hr : 0 < r) (b : ℝ) :
    IntegrableOn (fun y => Q (r*y)) (Ioi b) := by
  by_contra h
  have z : (∫ x in Ioi b, Q (r*x)) = 0 := integral_undef h
  rcases le_total (r*b) 1 with l|l
  · rw [tailLow hr l] at z
    have u := (sub_eq_zero.mp z)
    rw [← u,mul_div_cancel₀ _ hr.ne'] at l
    norm_num at l
  rw [tailHigh hr l] at z
  have a : 0 < 1+r*b := by linarith
  exact (by positivity : 0 < (1+r*b)*exp (1-r*b)/r).ne z.symm

def mid (x : ℝ) := (4-x)*exp (x-1)/x
def factor (x : ℝ) := mid (min 2 (max 1 x))

lemma midDecr : AntitoneOn mid (Icc 1 2) := by
  let d := fun x : ℝ => -(exp (x-1)*(x-2)^2)/x^2
  have pos (x) (hx : x ∈ Icc (1:ℝ) 2) : 0 < x := zero_lt_one.trans_le hx.1
  apply antitoneOn_of_hasDerivWithinAt_nonpos (f':=d) (convex_Icc ..)
  · unfold mid
    apply ContinuousOn.div (by fun_prop) (by fun_prop)
    exact fun x hx => (pos x hx).ne'
  · intro x hx
    have px := pos x (interior_subset hx)
    have j := hasDerivAt_id' x
    have z := ((j.const_sub 4).mul (j.sub_const 1).exp).div j px.ne'
    apply HasDerivAt.hasDerivWithinAt
    unfold mid d
    convert z using 1
    simp only [Pi.mul_apply]
    field_simp
    ring
  intro x _
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (sq_nonneg _)

lemma factorDecr : Antitone factor := by
  intro x y h
  exact midDecr ⟨le_min (by norm_num) (le_max_left ..),min_le_left ..⟩
    ⟨le_min (by norm_num) (le_max_left ..),min_le_left ..⟩ (by gcongr)

lemma futureMass {r x : ℝ} (hr : 0 < r) :
    (∫ y in Ioi (max 0 (x-r⁻¹)), Q (r*y)) = factor (r*x) / r * Q (r*x) := by
  have e : r*r⁻¹=1 := mul_inv_cancel₀ hr.ne'
  by_cases a : r*x ≤ 1
  · have b : x ≤ r⁻¹ := le_of_mul_le_mul_left (a.trans_eq e.symm) hr
    rw [max_eq_left (sub_nonpos.mpr b),tailLow hr (by simp)]
    norm_num [factor,mid,Q,a,max_eq_left a]
  have b : r⁻¹ ≤ x := le_of_mul_le_mul_left (e.le.trans (not_le.mp a).le) hr
  rw [max_eq_right (sub_nonneg.mpr b),Q,ite_eq_right a,factor,max_eq_right (not_le.mp a).le]
  by_cases c : r*x ≤ 2
  · rw [tailLow hr (by rw [mul_sub,e];linarith),min_eq_right c,mid]
    have z : 0 < x := (inv_pos.mpr hr).trans_le b
    rw [show (4-r*x)*exp (r*x-1) / (r*x) / r * (r*x*exp (1-r*x)) =
      (4-r*x)/r*(exp (r*x-1)*exp (1-r*x)) by field_simp,← exp_add,
      show r*x-1+(1-r*x)=0 by ring,exp_zero]
    field_simp
    ring
  rw [tailHigh hr (by rw [mul_sub,e];linarith),min_eq_left (not_le.mp c).le,mid,
    mul_sub r x,e,show 1-(r*x-1)=1+(1-r*x) by ring,exp_add]
  norm_num
  ring
end
end Tangent
#print axioms Tangent.factorDecr
#print axioms Tangent.futureMass
