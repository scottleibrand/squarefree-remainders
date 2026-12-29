import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp

/-! The update at a common ancestor sees an outside input x and its
own coefficient c. The exponential of minus the normalized increment
is exactly the derivative in c. -/

namespace Ties
open Real Set
noncomputable section

def soft (t x : ℝ) := t * log (2 + exp (x/t))

def gate (x : ℝ) := exp x / (2+exp x)

theorem gate_mono : Monotone gate := by
  intro x y h
  unfold gate
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [exp_le_exp.mpr h]

lemma gate_id {t : ℝ} (ht : 0 < t) (x : ℝ) :
    exp (-((soft t x-x)/t)) = gate (x/t) := by
  rw [← neg_div]
  unfold soft
  rw [neg_sub,sub_div,mul_div_cancel_left₀ _ ht.ne',exp_sub,exp_log (by positivity)]
  rfl

theorem soft_hasDerivAt {t : ℝ} (ht : 0 < t) (x : ℝ) :
    HasDerivAt (soft t) (gate (x/t)) x := by
  have hh := ((((hasDerivAt_id' x).div_const t).exp.const_add 2).log
    (by positivity)).const_mul t
  unfold soft gate
  convert hh using 1
  field_simp

lemma soft_mono {t : ℝ} (ht : 0 < t) : StrictMono (soft t) := by
  intro x y h
  exact mul_lt_mul_of_pos_left (log_lt_log (by positivity)
    (add_lt_add_right (exp_lt_exp.mpr ((div_lt_div_iff_of_pos_right ht).mpr h)) 2)) ht

theorem soft_short {t : ℝ} (ht : 0 < t) {x y : ℝ} (h : x ≤ y) :
    soft t y - soft t x ≤ y - x := by
  have hm : MonotoneOn (fun x => x - soft t x) (Icc x y) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc x y)
      (fun z _ => ((hasDerivAt_id' z).sub
        (soft_hasDerivAt ht z)).continuousAt.continuousWithinAt)
      (fun z _ => ((hasDerivAt_id' z).sub (soft_hasDerivAt ht z)).hasDerivWithinAt)
      (fun z _ => sub_nonneg.mpr (by
        unfold gate
        rw [div_le_iff₀ (by positivity)]
        linarith))
  have a : x - soft t x ≤ y - soft t y :=
    hm (left_mem_Icc.mpr h) (right_mem_Icc.mpr h) h
  linarith

/-- Only differences of prefix sums stay ordered. Individual changes
to coefficients can have either sign. -/
theorem prefix_keep {t : ℝ} (ht : 0 < t) (x a b : ℝ) :
    min a b ≤ a + soft t (x+b-a) - soft t x := by
  rcases le_total a b with h|h
  · rw [min_eq_left h]
    linarith [(soft_mono ht).monotone (show x ≤ x+b-a by linarith)]
  · rw [min_eq_right h]
    linarith [soft_short ht (show x+b-a ≤ x by linarith)]

lemma leaf_gain {t B : ℝ} (ht : 0 < t) (hb : B ≤ 2/5*t*log 2) :
    t*log (5/2) ≤ soft t B - B := by
  have p : (2:ℝ)/5 * log 2 < log (4/3) := by
    have h := log_lt_log (show (0:ℝ)<2^2 by norm_num)
      (show (2:ℝ)^2 < (4/3)^5 by norm_num)
    rw [log_pow,log_pow] at h
    norm_num at h
    linarith
  have hh : exp (B/t) ≤ 4/3 := by
    apply le_trans _ (exp_log (by norm_num : (0:ℝ)<4/3)).le
    exact exp_le_exp.mpr (le_trans ((div_le_iff₀ ht).mpr (by linarith)) p.le)
  have q : gate (B/t) ≤ 2/5 := by
    unfold gate
    rw [div_le_iff₀ (by positivity)]
    linarith
  have e : (2:ℝ)/5 = exp (-(log (5/2))) := by
    rw [exp_neg,exp_log (by norm_num)]
    norm_num
  rw [← gate_id ht B,e,exp_le_exp,neg_le_neg_iff,le_div_iff₀ ht,mul_comm] at q
  exact q

#print axioms soft_hasDerivAt
#print axioms prefix_keep
#print axioms leaf_gain
end
end Ties
