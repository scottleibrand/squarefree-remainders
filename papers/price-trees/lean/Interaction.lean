import Curvature
import Mathlib.Tactic.LinearCombination

/-! For two equal prices, processing the pair in the opposite order
changes the slope at the first vertex. Everything here is in units of
their common price. c is the sum of the negative common coefficients. -/

namespace Ties
open Real Set
noncomputable section

def after (y x c : ℝ) := y + (lg (x+c) - lg x)

lemma after_range {y c : ℝ} (x : ℝ) (hc : c ≤ 0)
    (hy : y ∈ band) (h : y+c ∈ band) : after y x c ∈ band := by
  have e : soft 1 = lg := by funext u; simp [soft,lg]
  have a := (soft_mono (t:=1) (by norm_num)).monotone (show x+c ≤ x by linarith)
  have b := soft_short (t:=1) (by norm_num) (show x+c ≤ x by linarith)
  rw [e] at a b
  unfold after
  exact ⟨by linarith [h.1],by linarith [hy.2]⟩

lemma table (x y c : ℝ) :
    gate (after y x c) = exp y * (2+exp x * exp c) /
       (4+2*exp x+2*exp y+exp x*exp y*exp c) := by
  have h : exp (after y x c) = exp y * ((2+exp x*exp c)/(2+exp x)) := by
    unfold after lg
    rw [exp_add,exp_sub,exp_log (by positivity),exp_log (by positivity),exp_add]
  unfold gate
  rw [h]
  field_simp
  ring

lemma marginals (x y c : ℝ) :
    gate (after x y c) = (1-gate (after y x c))*gate x + gate (after y x c)*gate (x+c) := by
  rw [table,table,show 4+2*exp y+2*exp x+exp y*exp x*exp c =
    4+2*exp x+2*exp y+exp x*exp y*exp c by ring]
  unfold gate
  rw [exp_add]
  field_simp
  ring

lemma mix_gain {x y z p : ℝ} (hx : x ∈ band) (hy : y ∈ band) (hz : z ∈ band)
    (hp : 1/5 ≤ p) (hu : p ≤ 1/2)
    (h : gate z = (1-p)*gate x + p*gate y) :
    (y-x)^2/200 ≤ entropy z - ((1-p)*entropy x + p*entropy y) := by
  have a := mul_le_mul_of_nonneg_left (curvature hx hz) (by linarith : 0 ≤ 1-p)
  have b := mul_le_mul_of_nonneg_left (curvature hy hz) (by linarith : 0 ≤ p)
  have e : 1/10 ≤ p*(1-p) := by nlinarith
  have w : p*(1-p)*(y-x)^2/20 ≤ entropy z - ((1-p)*entropy x+p*entropy y) := by
    rw [entropy,h]
    linear_combination a + b + (1/20)*sq_nonneg (z-((1-p)*x+p*y))
  linarith [mul_le_mul_of_nonneg_right e (sq_nonneg (y-x))]

def jump (x y c : ℝ) := entropy (after x y c) -
  ((1-gate (after y x c))*entropy x + gate (after y x c)*entropy (x+c))

theorem tie_gain {x y c : ℝ} (hx : x ∈ band) (hy : y ∈ band) (hc : c ≤ 0)
    (hxc : x+c ∈ band) (hyc : y+c ∈ band) : c^2/200 ≤ jump x y c := by
  obtain ⟨p,q⟩ := gate_limits (after_range x hc hy hyc)
  have h := mix_gain hx hxc (after_range y hc hx hxc) p q (marginals x y c)
  simpa only [add_sub_cancel_left,jump] using h

#print axioms tie_gain
end
end Ties
