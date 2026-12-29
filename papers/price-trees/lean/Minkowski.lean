import Finite

/-! Ordering two nested soft updates. The transformed higher-price
update is concave in the exponential coordinate of the lower price.
This is the two-point inequality behind sorting. -/
namespace Ties
open Real
noncomputable section

def bend (t x c : ℝ) := soft t (x+c)-soft t x

lemma bend_exp {t : ℝ} (h : 0 < t) (x c : ℝ) :
    exp (bend t x c / t) = (1-gate (x/t)) + gate (x/t)*exp (c/t) := by
  unfold bend gate soft
  rw [sub_div,mul_div_cancel_left₀ _ h.ne',mul_div_cancel_left₀ _ h.ne',
    exp_sub,exp_log (by positivity),exp_log (by positivity),add_div x c,exp_add]
  field_simp
  ring

def ratioSlope (t u y s : ℝ) :=
  exp ((1/t-1/u)*(bend u y s-s) + (y-soft u y)/u)

variable {t u : ℝ}

lemma ratio_identity (hu : 0 < u) (t y s : ℝ) :
    ratioSlope t u y s * exp (s/t) = exp (bend u y s/t) * gate ((y+s)/u) := by
  rw [ratioSlope,←gate_id hu,←exp_add,←exp_add]
  congr 1
  unfold bend
  ring

lemma ratio_antitone (ht : 0 < t) (e : t ≤ u) (y : ℝ) :
    Antitone (ratioSlope t u y) := by
  intro a b h
  unfold ratioSlope
  apply exp_le_exp.mpr
  apply add_le_add_left
  apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr (one_div_le_one_div_of_le ht e))
  unfold bend
  linarith [soft_short (ht.trans_le e) (show y+a ≤ y+b by linarith)]

lemma ratio_support (ht : 0 < t) (e : t ≤ u) (y b c : ℝ) :
    exp (bend u y c/t) - ratioSlope t u y b * exp (c/t) ≤
    exp (bend u y b/t) - ratioSlope t u y b * exp (b/t) := by
  have hu := ht.trans_le e
  let f := fun s => ratioSlope t u y b * exp (s/t) - exp (bend u y s/t)
  let d := fun s => (ratioSlope t u y b - ratioSlope t u y s) * exp (s/t) / t
  have df (s : ℝ) : HasDerivAt f (d s) s := by
    have v : HasDerivAt (bend u y) (gate ((y+s)/u)) s := by
      have g := ((soft_hasDerivAt hu (y+s)).comp s ((hasDerivAt_id' s).const_add y)).sub_const
        (soft u y)
      rw [mul_one] at g
      exact g
    have a := (((hasDerivAt_id' s).div_const t).exp.const_mul
      (ratioSlope t u y b)).sub (v.div_const t).exp
    convert a using 1
    unfold d
    rw [sub_mul,ratio_identity hu]
    ring
  have g := local_min f d b df (fun s h => div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (ratio_antitone ht e y h)) (exp_pos _).le) ht.le)
    (fun s h => div_nonneg (mul_nonneg (sub_nonneg.mpr (ratio_antitone ht e y h))
      (exp_pos _).le) ht.le) c
  unfold f at g
  linarith

theorem bend_order (ht : 0 < t) (e : t ≤ u) (x y c : ℝ) :
    bend t x (bend u y c) ≤ bend u y (bend t x c) := by
  let b := bend t x c
  have h : 0 ≤ gate (x/t) := by unfold gate; positivity
  have k : gate (x/t) ≤ 1 := by
    unfold gate; rw [div_le_iff₀ (by positivity)]; linarith
  have a := mul_le_mul_of_nonneg_left (ratio_support ht e y b 0) (sub_nonneg.mpr k)
  have d := mul_le_mul_of_nonneg_left (ratio_support ht e y b c) h
  have z : bend u y 0 = 0 := by simp [bend]
  rw [z,zero_div,exp_zero] at a
  rw [←div_le_div_iff_of_pos_right ht,←exp_le_exp,bend_exp ht]
  have eq : exp (b/t) = _ := bend_exp ht x c
  change _ ≤ exp (bend u y b / t)
  rw [eq] at a d
  linarith only [a,d]

#print axioms bend_order
end
end Ties
