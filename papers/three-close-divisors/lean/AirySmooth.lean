import AiryOrder

/-! Area smoothing for quadratic initial and terminal growth. The ratio
of two quadratics admits a uniform global second-order upper bound. -/
noncomputable section
open Real MeasureTheory Set
namespace AiryODE.Smoothing
variable {p q c d t h : ℝ}

def poly (c t : ℝ) := 1+c^2*t^2
def ramp (c p t : ℝ) := poly c t * gauge (p^2) t

theorem poly_one (c t : ℝ) : 1 ≤ poly c t := by unfold poly; simp;positivity
theorem poly_pos (c t : ℝ) : 0 < poly c t := one_pos.trans_le (poly_one _ _)
theorem gaugeP (p t : ℝ) : 0 < gauge (p^2) t := inv_pos.mpr (poly_pos _ _)
theorem ramp_pos (c p t : ℝ) : 0 < ramp c p t := mul_pos (poly_pos _ _) (gaugeP _ _)
theorem ramp_div (c p t : ℝ) : ramp c p t = poly c t / poly p t := by
  rw [ramp,div_eq_mul_inv];rfl
@[simp] theorem ramp_same (c t : ℝ) : ramp c c t = 1 := by
  rw [ramp_div,div_self (poly_pos _ _).ne']
@[simp] theorem ramp_start (c t : ℝ) : ramp c 0 t = poly c t := by
  simp [ramp_div,poly]
@[simp] theorem ramp_end (p t : ℝ) : ramp 0 p t = gauge (p^2) t := by
  simp [ramp,poly]
@[fun_prop] theorem ramp_cont (c p : ℝ) : Continuous (ramp c p) := by
  simp_rw [show ramp c p = (fun t => poly c t / poly p t) from funext (ramp_div c p)]
  exact Continuous.div (by unfold poly;fun_prop) (by unfold poly;fun_prop)
    (fun _ => (poly_pos _ _).ne')

theorem opposite (c p x y : ℝ) :
    (poly c y-poly c x)*(gauge (p^2) y-gauge (p^2) x) ≤ 0 := by
  change (poly c y-poly c x)*((poly p y)⁻¹-(poly p x)⁻¹) ≤ 0
  rcases le_total (x^2) (y^2) with u|u
  · apply mul_nonpos_of_nonneg_of_nonpos
    · exact sub_nonneg.mpr (add_le_add le_rfl (mul_le_mul_of_nonneg_left u (sq_nonneg _)))
    exact sub_nonpos.mpr (inv_anti₀ (poly_pos _ _)
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left u (sq_nonneg _))))
  · apply mul_nonpos_of_nonpos_of_nonneg
    · exact sub_nonpos.mpr (add_le_add le_rfl (mul_le_mul_of_nonneg_left u (sq_nonneg _)))
    exact sub_nonneg.mpr (inv_anti₀ (poly_pos _ _)
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left u (sq_nonneg _))))

theorem gauge_upper (p t z : ℝ) :
    gauge (p^2) (t+z) ≤ gauge (p^2) t *
      (1+linearTerm (p^2) t*z+2*p^2*z^2) := by
  rcases (sq_nonneg p).eq_or_lt with a|a
  · simp [← a,gauge,linearTerm]
  exact gauge_global a t z

def slope (c p t : ℝ) :=
  2*c^2*t*gauge (p^2) t + ramp c p t * linearTerm (p^2) t

theorem quadratic (hc : c^2 ≤ 1) (hp : p^2 ≤ 1) (t z : ℝ) :
    ramp c p (t+z) ≤ ramp c p t + slope c p t*z + 3*ramp c p t*z^2 := by
  have a := opposite c p t (t+z)
  have b := mul_le_mul_of_nonneg_left (gauge_upper p t z) (poly_pos c t).le
  have k : c^2 ≤ poly c t := hc.trans (poly_one _ _)
  have r := mul_le_mul_of_nonneg_right k
    (mul_nonneg (gaugeP p t).le (sq_nonneg z))
  have v := mul_le_mul_of_nonneg_right hp (mul_nonneg (ramp_pos c p t).le (sq_nonneg z))
  unfold slope ramp poly at *
  linarith only [a,b,r,v]

theorem move (ht : 0 ≤ t) (hq : p ≤ q) (h : 2*(q-p) ≤ d) :
    poly q t ≤ exp (d*t) * poly p t := by
  set x := p*t
  set y := (q-p)*t
  have h0 : 0 ≤ y := mul_nonneg (sub_nonneg.mpr hq) ht
  have f : poly q t = 1+(x+y)^2 := by unfold poly x y;ring
  have a : poly p t = 1+x^2 := by unfold poly x;ring
  have r : 1+(x+y)^2 ≤ (1+y)^2*(1+x^2) := by
    linarith only [h0,mul_nonneg h0 (sq_nonneg (2*x-1)),sq_nonneg (x*y)]
  rw [f,a]
  refine r.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  have z := pow_le_pow_left₀ (show 0 ≤ 1+y by linarith)
    (show 1+y ≤ exp y by linarith [add_one_le_exp y]) 2
  rw [sq (exp y),← exp_add] at z
  exact z.trans (exp_le_exp.mpr (show y+y ≤ d*t by
    unfold y;linarith [mul_le_mul_of_nonneg_right h ht]))

theorem suppress (c : ℝ) (ht : 0 ≤ t) (hq : p ≤ q)
    (h : 2*(q-p) ≤ d) : exp (-(d*t)) * ramp c p t ≤ ramp c q t := by
  rw [ramp_div,ramp_div,exp_neg,inv_mul_eq_div,← div_mul_eq_div_div]
  have k := move ht hq h
  rw [mul_comm] at k
  exact div_le_div_of_nonneg_left (poly_pos _ _).le (poly_pos _ _) k

#print axioms opposite
#print axioms quadratic
#print axioms suppress
end AiryODE.Smoothing
