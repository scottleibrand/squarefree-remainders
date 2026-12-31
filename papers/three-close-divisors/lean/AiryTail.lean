import AiryZero
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Real.Sqrt

/-! Elementary one-sided energy controls and decay, without imported special-function estimates. -/
noncomputable section
open Real Set
namespace AiryODE

-- A nonpositive function cannot have a uniformly positive derivative on a ray.
theorem no_growth {u v : ℝ → ℝ} {x c : ℝ} (hc : 0 < c)
    (hd : ∀ y, HasDerivAt u (v y) y)
    (low : ∀ y ≥ x, c ≤ v y) (up : ∀ y ≥ x, u y ≤ 0) : False := by
  let y := x + (1-u x)/c
  have hy : x < y := lt_add_of_pos_right _ (div_pos (by linarith [up x le_rfl]) hc)
  obtain ⟨t,ht,e⟩ := chord hy (fun s _ => hd s)
  have h : c * (y-x) = 1-u x := by
    unfold y
    rw [add_sub_cancel_left, mul_div_cancel₀ _ hc.ne']
  linarith only [e,h,up y hy.le,mul_le_mul_of_nonneg_right (low t ht.1.le)
    (sub_nonneg.mpr hy.le)]

def E (a x : ℝ) := (x+a) * Ai.f x^2 - Ai.g x^2

theorem dE (a x : ℝ) :
    HasDerivAt (E a) (Ai.f x^2 + 2*a*Ai.f x*Ai.g x) x := by
  have h := (((hasDerivAt_id' x).add_const a).mul ((Ai.df x).pow 2)).sub ((Ai.dg x).pow 2)
  convert h using 1
  · funext t; rfl
  simp only [Pi.pow_apply]
  ring

theorem energy_lower {x : ℝ} (hx : 0 ≤ x) : x*Ai.f x^2 ≤ Ai.g x^2 := by
  by_contra! h
  have hp : 0 < E 0 x := by simp [E,h]
  apply no_growth hp Ai.dg _ (fun y hy => Ai_noninc (hx.trans hy))
  intro y hy
  have hs := rise hy (fun t _ => dE 0 t) (fun t _ => by simpa using sq_nonneg (Ai.f t))
  have b : y * Ai.f y^2 ≤ y * Ai.f y :=
    mul_le_mul_of_nonneg_left (by nlinarith [Ai_le (hx.trans hy),Ai_pos (hx.trans hy)]) (hx.trans hy)
  unfold E at hs ⊢
  linarith only [hs,b,sq_nonneg (Ai.g y)]

theorem decay_slope {x : ℝ} (hx : 0 ≤ x) : Ai.g x ≤ -√x * Ai.f x := by
  have u : (√x * Ai.f x)^2 ≤ (-Ai.g x)^2 := by
    rw [mul_pow,Real.sq_sqrt hx, neg_sq]
    exact energy_lower hx
  have h := le_of_sq_le_sq u (neg_nonneg.mpr (Ai_noninc hx))
  linarith

theorem steep {x : ℝ} (hx : 1 ≤ x) : Ai.g x ≤ -Ai.f x := by
  have hp := zero_le_one.trans hx
  have a : 1 ≤ √x := by simpa using Real.sqrt_le_sqrt hx
  linarith [decay_slope hp, mul_le_mul_of_nonneg_right a (Ai_pos hp).le]

theorem energy_upper {x : ℝ} (hx : 1 ≤ x) : Ai.g x^2 ≤ (x+1)*Ai.f x^2 := by
  by_contra! h
  have hn : 0 < -E 1 x := by unfold E; linarith
  apply no_growth (Real.sqrt_pos.mpr hn) (u := fun t => -Ai.f t)
    (v := fun t => -Ai.g t) (fun y => (Ai.df y).neg) _
    (fun y hy => neg_nonpos.mpr (Ai_pos (zero_le_one.trans (hx.trans hy))).le)
  intro y hy
  have hp := zero_le_one.trans (hx.trans hy)
  have hs := fall hy (fun t _ => dE 1 t) (fun t ht => by
    have a := hx.trans ht.1.le
    linarith [mul_le_mul_of_nonneg_left (steep a) (Ai_pos (zero_le_one.trans a)).le,
      sq_nonneg (Ai.f t)])
  apply le_of_sq_le_sq _ (neg_nonneg.mpr (Ai_noninc hp))
  rw [Real.sq_sqrt hn.le,neg_sq]
  unfold E at hs ⊢
  linarith only [hs, mul_nonneg (show 0 ≤ y+1 by linarith) (sq_nonneg (Ai.f y))]

theorem vel_tail {x : ℝ} (hx : 1 ≤ x) : |Ai.g x| ≤ (1+√x)*Ai.f x := by
  have hp := zero_le_one.trans hx
  apply le_of_sq_le_sq _ (mul_nonneg (by positivity) (Ai_pos hp).le)
  rw [sq_abs,mul_pow]
  exact (energy_upper hx).trans (mul_le_mul_of_nonneg_right
    (by nlinarith [Real.sq_sqrt hp,Real.sqrt_nonneg x]) (sq_nonneg _))

-- Compare from x/2 to x using a constant logarithmic derivative.
theorem tail {x : ℝ} (hx : 0 ≤ x) : Ai.f x ≤ exp (-(x*√x)/4) := by
  let k := √x/2
  let u := fun y => exp (k*y)*Ai.f y
  have h : u x ≤ u (x/2) := by
    apply fall (show x/2 ≤ x by linarith) (v := fun y =>
      exp (k*y)*k*Ai.f y+exp (k*y)*Ai.g y)
    · intro t _
      have dh := (((hasDerivAt_id' t).const_mul k).exp).mul (Ai.df t)
      rw [mul_one] at dh
      exact dh
    · intro t ht
      have hp : 0 ≤ t := by linarith [ht.1]
      have ht' : k ≤ √t := by
        apply le_of_sq_le_sq _ (Real.sqrt_nonneg t)
        unfold k
        nlinarith [Real.sq_sqrt hp,Real.sq_sqrt hx,ht.1]
      have v : k*Ai.f t + Ai.g t ≤ 0 := by
        linarith only [decay_slope hp, mul_le_mul_of_nonneg_right ht' (Ai_pos hp).le]
      linarith only [mul_nonpos_of_nonneg_of_nonpos (exp_pos (k*t)).le v]
  apply le_of_mul_le_mul_left _ (exp_pos (k*x))
  rw [← exp_add, show k*x + -(x*√x)/4 = k*(x/2) by unfold k; ring]
  exact h.trans (mul_le_of_le_one_right (exp_pos _).le (Ai_le (by linarith)))

#print axioms energy_lower
#print axioms energy_upper
#print axioms vel_tail
#print axioms tail
end AiryODE

namespace AiryODE

theorem representation (u : Solution) (x : ℝ) :
    u.f x = u.f 0 * Ai.f x + (u.g 0 - u.f 0 * Ai.g 0) * B.f x := by
  have a := u.det B x
  have b := Ai.det u x
  simp only [B0,B0',Ai0,mul_one,mul_zero,sub_zero,one_mul] at a b
  have t : u.g 0-u.f 0*Ai.g 0 = Ai.f x*u.g x - Ai.g x*u.f x := by linarith
  rw [t, ← a]
  linarith only [congrArg (fun r => u.f x*r) (Ai_det x)]

theorem bounded_unique (u : Solution) {C : ℝ} (h : ∀ x ≥ 0, |u.f x| ≤ C)
    (x : ℝ) : u.f x = u.f 0 * Ai.f x := by
  let d := u.g 0 - u.f 0*Ai.g 0
  have he : d = 0 := by
    by_contra hd
    have hn := abs_pos.mpr hd
    have hc : 0 ≤ C := (abs_nonneg _).trans (h 0 le_rfl)
    let y := (C + |u.f 0| + 1)/|d|
    have hy : 0 < y := by unfold y; positivity
    have h1 : |d| *y ≤ |d*B.f y| := by
      rw [abs_mul,abs_of_pos (B_pos hy)]
      exact mul_le_mul_of_nonneg_left (B_lower hy.le) hn.le
    have h2 : |d*B.f y| ≤ C + |u.f 0| := by
      have r : d*B.f y = u.f y - u.f 0 * Ai.f y := by
        unfold d; linarith only [representation u y]
      rw [r]
      apply (abs_sub _ _).trans
      rw [abs_mul, abs_of_pos (Ai_pos hy.le)]
      exact add_le_add (h y hy.le) (mul_le_of_le_one_right (abs_nonneg _) (Ai_le hy.le))
    have e : |d| *y = C + |u.f 0| + 1 := mul_div_cancel₀ _ hn.ne'
    linarith
  unfold d at he
  rw [representation u x, he,zero_mul,add_zero]

#print axioms bounded_unique
end AiryODE

open Filter Topology
namespace AiryODE
theorem vanishes : Tendsto Ai.f atTop (𝓝 0) := by
  have h : Tendsto (fun x : ℝ => -(x*√x)/4) atTop atBot := by
    apply tendsto_atBot.2
    intro b
    filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop (-4*b)] with x hx hx'
    have r : 1 ≤ √x := by simpa using Real.sqrt_le_sqrt hx
    nlinarith
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (Real.tendsto_exp_atBot.comp h)
    ((eventually_ge_atTop 0).mono fun _ hx => (Ai_pos hx).le)
    ((eventually_ge_atTop 0).mono fun _ hx => tail hx)
#print axioms vanishes
end AiryODE
