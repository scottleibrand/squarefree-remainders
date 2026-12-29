import Interaction

/-! The accumulated pressures from two adjacent tied vertices.
The parameter s varies the price of the distinguished vertex while the
other remains at the fixed unit price. Both orders are kept fixed when
taking the two derivatives. -/

namespace Ties
open Real
noncomputable section

theorem soft_price {t : ℝ} (ht : 0 < t) (x : ℝ) :
    HasDerivAt (fun s => soft s x) (entropy (x/t)) t := by
  have g := (hasDerivAt_const (x := t) (c := x)).div (hasDerivAt_id' t) ht.ne'
  have e := (hasDerivAt_id' t).mul ((lg_deriv (x/t)).comp t g)
  unfold entropy gate lg
  convert e using 1 <;> try rfl
  simp only [Function.comp_apply, lg, gate]
  field_simp
  ring

lemma soft_one (x : ℝ) : soft 1 x = lg x := by simp [soft,lg]

def first (x y c s : ℝ) := soft s x + lg (y + (soft s (x+c) - soft s x))
def second (x y c s : ℝ) := lg y + soft s (after x y c)

lemma exp_first (x y c : ℝ) :
    exp (first x y c 1) = 4 + 2*exp x + 2*exp y + exp x*exp y*exp c := by
  unfold first
  rw [soft_one,soft_one]
  unfold lg
  rw [exp_add,exp_log (by positivity),exp_log (by positivity),
      exp_add y,exp_sub,exp_log (by positivity),exp_log (by positivity),exp_add]
  field_simp
  ring

theorem tie_value (x y c : ℝ) : first x y c 1 = second x y c 1 := by
  have e : second x y c 1 = first y x c 1 := by simp [first,second,after,soft_one]
  apply Real.exp_injective
  rw [e,exp_first,exp_first]
  ring

lemma dfirst (x y c : ℝ) :
    HasDerivAt (first x y c)
      ((1-gate (after y x c))*entropy x + gate (after y x c)*entropy (x+c)) 1 := by
  have h (z) : HasDerivAt (fun s => soft s z) (entropy z) 1 := by
    simpa only [div_one] using soft_price zero_lt_one z
  have g := ((h (x+c)).sub (h x)).const_add y
  have e := (h x).add ((lg_deriv _).comp 1 g)
  convert e using 1
  · rfl
  simp only [Pi.sub_apply,soft_one,after]
  ring

lemma dsecond (x y c : ℝ) :
    HasDerivAt (second x y c) (entropy (after x y c)) 1 := by
  have h := (soft_price zero_lt_one (after x y c)).const_add (lg y)
  rw [div_one] at h
  exact h

theorem pair_derivative (x y c : ℝ) :
    HasDerivAt (second x y c - first x y c) (jump x y c) 1 :=
  (dsecond x y c).sub (dfirst x y c)

#print axioms tie_value
#print axioms pair_derivative
end
end Ties
