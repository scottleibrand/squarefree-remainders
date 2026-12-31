import NoGap
import Mathlib.Analysis.Calculus.Deriv.MeanValue
open MeasureTheory Real Set
namespace NoGap

-- A local ground-state transform. The log derivative is only used at x ≥ h.
theorem edge {w : ℝ → ℝ} {α β x h : ℝ} (a b : ℝ)
    (ode : ∀ y > 0, HasDerivAt w (α*y - β - w y ^ 2) y)
    (ha : 0 ≤ α) (hh : 0 < h) (hx : 0 ≤ x) :
    h*w (x+2*h)*b^2 - h*w (x+h)*a^2 ≤
      (a-b)^2 + h^2*(α*(x+2*h)-β)*((a^2+b^2)/2 - (a-b)^2/6) := by
  let v := fun t : ℝ => a+t*(b-a)
  let y := fun t : ℝ => x+h+t*h
  let c := h^2*(α*(x+2*h)-β)
  let F := fun t => t*(a-b)^2 + c*(t*(a^2+a*v t+(v t)^2)/3) - h*w (y t)*(v t)^2
  let D := fun t => (a-b)^2+c*(v t)^2 -
    (h*((α*y t - β - w (y t)^2)*h)*(v t)^2 + h*w (y t)*(2*v t*(b-a)))
  have df (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : HasDerivAt F (D t) t := by
    have di := hasDerivAt_id' t
    have dv : HasDerivAt v (b-a) t := by
      simpa [v] using (di.mul_const (b-a)).const_add a
    have dy : HasDerivAt y h t := by
      simpa [y] using (di.mul_const h).const_add (x+h)
    have dw := (ode (y t) (by unfold y; nlinarith [mul_nonneg ht.1 hh.le])).comp t dy
    have du := ((di.mul_const ((a-b)^2)).add
      ((di.mul (((dv.const_mul a).const_add (a^2)).add (dv.pow 2))).div_const 3 |>.const_mul c)).sub
      ((dw.const_mul h).mul (dv.pow 2))
    convert du using 1
    · rfl
    simp only [D, v, Function.comp_apply, Pi.pow_apply, Pi.add_apply]
    ring
  have mono : MonotoneOn F (Icc 0 1) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (f' := D) (convex_Icc _ _)
    · exact fun t ht => (df t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (df t (interior_subset ht)).hasDerivWithinAt
    · intro t ht
      have h1 : t ≤ 1 := (interior_subset ht : t ∈ Icc (0:ℝ) 1).2
      have hz := mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg h) ha)
        (mul_nonneg (sub_nonneg.mpr h1) hh.le)) (sq_nonneg (v t))
      have hs := sq_nonneg (b-a-h*w (y t)*v t)
      unfold D c y
      unfold y at hs
      linarith only [hz,hs]
  have r := mono (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_le_one
  simp only [F,v,y,c,zero_mul,one_mul,add_zero,show a+(b-a) = b by ring,
    show x+h+h = x+2*h by ring] at r
  linarith only [r]

#print axioms edge

variable {μ : Measure ℝ}

theorem slice {w F : ℝ → ℝ} {α β h : ℝ}
    (ode : ∀ y > 0, HasDerivAt w (α*y - β - w y ^ 2) y)
    (ha : 0 ≤ α) (hh : 0 < h) (zero : ∀ x < 0, F x = 0)
    (shift : MeasurePreserving (fun x => x-h) μ μ)
    (mass : Integrable (fun x => F x ^ 2) μ)
    (moment : Integrable (fun x => x * F x ^ 2) μ)
    (flux : Integrable (fun x => h*w (x+2*h)*F x^2) μ)
    (energy : Integrable (fun x => (F (x-h)-F x)^2) μ) :
    h^2*((β-3*α*h)*(∫ x, F x^2 ∂μ) - α*(∫ x, x*F x^2 ∂μ)) ≤
      (1+β*h^2/6)*(∫ x, (F (x-h)-F x)^2 ∂μ) := by
  let G := fun x => h*w (x+2*h)*F x^2
  let R := fun x => h^2*α*(x*F x^2) + (h^2*(3*α*h-β))*F x^2
  let T := fun x : ℝ => x-h
  let Q := fun x => (F (x-h)-F x)^2
  have ir : Integrable R μ := (moment.const_mul _).add (mass.const_mul _)
  have ig : Integrable G μ := flux
  have iq : Integrable Q μ := energy
  have e : MeasurableEmbedding T := (Homeomorph.subRight h).measurableEmbedding
  have pw (x : ℝ) :
      2*(G x-G (T x)) ≤ (2*(1+β*h^2/6))*Q x + (R x + R (T x)) := by
    unfold G R Q T
    by_cases hx : 0 ≤ x
    · rw [show x-h+2*h=x+h by ring]
      have p := edge (F (x-h)) (F x) ode ha hh hx
      have z := mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg h) ha)
        (show 0 ≤ x+2*h by linarith)) (sq_nonneg (F (x-h)-F x))
      have z' := mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg h) ha) hh.le) (sq_nonneg (F x))
      linarith only [p,z,z']
    · simp [zero x (by linarith),zero (x-h) (by linarith)]
  have it : Integrable (fun x => G (T x)) μ := shift.integrable_comp_of_integrable ig
  have jt : Integrable (fun x => R (T x)) μ := shift.integrable_comp_of_integrable ir
  have h1 : Integrable (fun x => G x-G (T x)) μ := ig.sub it
  have h2 : Integrable (fun x => R x+R (T x)) μ := ir.add jt
  have l : (∫ x, 2*(G x-G (T x)) ∂μ) ≤
      ∫ x, (2*(1+β*h^2/6))*Q x + (R x + R (T x)) ∂μ :=
    integral_mono (h1.const_mul _) ((iq.const_mul _).add h2) pw
  have tr (f : ℝ → ℝ) : (∫ x, f (T x) ∂μ) = ∫ x, f x ∂μ := shift.integral_comp e f
  rw [integral_const_mul, integral_sub ig it, tr, integral_add (iq.const_mul _) h2,
    integral_const_mul, integral_add ir jt, tr] at l
  unfold R Q at l
  rw [integral_add (moment.const_mul _) (mass.const_mul _), integral_const_mul,
    integral_const_mul] at l
  linarith only [l]

#print axioms slice

theorem cubic {L M h Q α β r : ℝ} (hl : 0 ≤ L) (hm : 0 ≤ M)
    (hh : 0 ≤ h) (ha : 0 ≤ α) (hr : 0 ≤ r) (root : β/6 = r^2)
    (ray : h^2*((β-3*α*h)*L - α*M) ≤ (1+β*h^2/6)*Q) :
    (β*L - α*M)*h^2 - ((3*α + β*r)*L)*h^3 ≤ Q := by
  have hb : 0 ≤ β := by linarith [sq_nonneg r]
  have c : β*h^2/6 = (r*h)^2 := by rw [mul_div_right_comm, root, mul_pow]
  rw [c] at ray
  have g : 0 ≤ 1+(r*h)^2-r*h := by nlinarith [sq_nonneg (r*h-1/2)]
  have p := mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hb hl) (sq_nonneg h))
    (mul_nonneg hr hh)) g
  have z := mul_nonneg (sq_nonneg (r*h)) (mul_nonneg (sq_nonneg h)
    (add_nonneg (mul_nonneg ha hm) (mul_nonneg (mul_nonneg
      (mul_nonneg (show (0:ℝ) ≤ 3 by norm_num) ha) hh) hl)))
  apply le_of_mul_le_mul_left _ (show 0 < 1+(r*h)^2 by positivity)
  linarith only [ray,p,z]

#print axioms cubic
end NoGap
