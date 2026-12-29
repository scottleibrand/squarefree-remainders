import Softplus

/-! The pressure increments and the derivative with respect to the
initial bonus use the same ordered traversal. The bonus enters the very
first update, and thereafter only the common root coefficient. -/

namespace Ties
open Real Set
noncomputable section

structure Update where
  t : ℝ
  ht : 0 < t
  input : ℝ
  subtract : ℝ

namespace Update

def next (u : Update) (c : ℝ) := soft u.t (u.input+c) - u.subtract
def increment (u : Update) (c : ℝ) := soft u.t (u.input+c) - (u.input+c)

theorem deriv (u : Update) (c : ℝ) :
    HasDerivAt u.next (exp (-(u.increment c/u.t))) c := by
  have e := ((soft_hasDerivAt u.ht (u.input+c)).comp c
    ((hasDerivAt_id' c).const_add u.input)).sub_const u.subtract
  rw [mul_one] at e
  unfold increment
  rw [gate_id u.ht]
  exact e

end Update

def finish : List Update → ℝ → ℝ
  | [],z => z
  | u::us,z => finish us (u.next z)

def height : List Update → ℝ → ℝ
  | [],_ => 0
  | u::us,z => u.increment z / u.t + height us (u.next z)

theorem pressure_deriv (us : List Update) (z : ℝ) :
    HasDerivAt (finish us) (exp (-height us z)) z := by
  induction us generalizing z with
  | nil =>
    simp only [height,neg_zero,exp_zero]
    exact hasDerivAt_id' _
  | cons u us ih =>
    have e := (ih (u.next z)).comp z (u.deriv z)
    rw [← exp_add,add_comm (-(height _ _)),← neg_add] at e
    exact e

/-- Drops across an interval of bonuses. The sign convention makes
the residual at a zero upper endpoint equal to minus the final
coefficient at the actual bonus. -/
def drop (us : List Update) (a b : ℝ) := finish us b - finish us a

theorem drop_small (us vs : List Update) {a b : ℝ} (hab : a ≤ b)
    (h : ∀ z ∈ Icc a b, log (5/2) ≤ height vs z - height us z) :
    drop vs a b ≤ (2/5) * drop us a b := by
  let f := fun z => (2:ℝ)/5 * finish us z - finish vs z
  have hd (z : ℝ) : HasDerivAt f
      ((2/5) * exp (-height us z) - exp (-height vs z)) z :=
    ((pressure_deriv us z).const_mul (2/5)).sub (pressure_deriv vs z)
  have hm : MonotoneOn f (Icc a b) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b)
      (fun z _ => (hd z).continuousAt.continuousWithinAt)
      (fun z _ => (hd z).hasDerivWithinAt)
    intro z hz
    have q := h z (interior_subset hz)
    have e : (2:ℝ)/5 = exp (-log (5/2)) := by
      rw [exp_neg, exp_log (by norm_num)]
      norm_num
    apply sub_nonneg.mpr
    rw [e,←exp_add,exp_le_exp]
    linarith
  have hh := hm (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab
  unfold f at hh
  unfold drop
  linarith

#print axioms pressure_deriv
#print axioms drop_small
end
end Ties
