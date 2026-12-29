import CenterCount

/-! A stronger lower constant from the middle window. The same c works at
every fixed width, so all bounded harmonic errors vanish as w grows last. -/
open Filter Topology Finset Real
noncomputable section
namespace CenterWindow

def HasConstant (c : ℝ) : Prop := ∀ w : ℝ, 0 < w → Tendsto
    (fun x : ℝ => squareSum w x / (x*log x)) atTop (𝓝 (w^2*c))

def cut (t : ℝ) : ℝ := exp t ^ 2

lemma cut_eq (t : ℝ) : cut t = exp (2*t) := by rw [cut,two_mul,exp_add,sq]
lemma log_cut (t : ℝ) : log (cut t) = 2*t := by rw [cut_eq,log_exp]
lemma cut_pos (t : ℝ) : 0 < cut t := by rw [cut_eq]; positivity
lemma cut_grows : Tendsto cut atTop atTop := by
  simp only [show cut = fun t => exp (2*t) from funext cut_eq]
  exact tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop (by norm_num : (0:ℝ) < 2))

def budget (w t : ℝ) : ℝ :=
  (3/π^2) * (w-2)^2 * (1-(w+1)/t) - (1/2)/t

lemma budget_limit (w : ℝ) : Tendsto (budget w) atTop (𝓝 ((3/π^2)*(w-2)^2)) := by
  have g : Tendsto (fun t : ℝ => t) atTop atTop := tendsto_id
  have h := (((g.const_div_atTop (w+1)).const_sub 1).const_mul
    ((3/π^2)*(w-2)^2)).sub (g.const_div_atTop (1/2))
  simpa only [sub_zero,mul_one,budget] using! h

lemma center_real {w t : ℝ} (hw : 2 ≤ w) (ht : w ≤ t) :
    budget w t * (cut t * log (cut t)) ≤ center (exp (t-w)) (exp t) (cut t) := by
  have hy := one_le_exp (sub_nonneg.mpr ht)
  have hyz := exp_le_exp.mpr (show t-w ≤ t by linarith)
  have e : log (exp t) - log (exp (t-w)) = w := by rw [log_exp,log_exp]; ring
  have h := center_bound hy hyz (hw.trans_eq e.symm)
  rw [e,log_exp] at h
  exact le_trans (le_of_eq (by
    rw [budget,log_cut,cut]
    have ht0 : 0 < t := by linarith
    field_simp
    ring)) h

theorem center_fixed {c : ℝ} (hc : HasConstant c) {w : ℝ} (hw : 2 ≤ w) :
    (3/π^2)*(w-2)^2 ≤ w^2*c := by
  have h := (hc w (by linarith)).comp cut_grows
  apply le_of_tendsto_of_tendsto (budget_limit w) h
  filter_upwards [eventually_ge_atTop w] with t ht
  have h0 : 0 < log (cut t) := by rw [log_cut]; linarith
  have he : log (exp t) - log (exp (t-w)) = w := by rw [log_exp,log_exp]; ring
  apply (le_div_iff₀ (mul_pos (cut_pos t) h0)).mpr
  exact (center_real hw ht).trans (center_le (exp_pos _) (exp_pos _) he _)

theorem remove_width {a : ℝ} (h : ∀ w : ℝ, 2 ≤ w → (3/π^2)*(w-2)^2 ≤ w^2*a) :
    3/π^2 ≤ a := by
  have g : Tendsto (fun w : ℝ => w) atTop atTop := tendsto_id
  have t := (((g.const_div_atTop 2).const_sub 1).pow 2).const_mul (3/π^2)
  rw [sub_zero,one_pow,mul_one] at t
  apply le_of_tendsto t
  filter_upwards [eventually_ge_atTop (2:ℝ)] with w hw
  have h0 : 0 < w := by linarith
  rw [show 1-(2:ℝ)/w = (w-2)/w by field_simp,div_pow,← mul_div_assoc,
    div_le_iff₀' (by positivity)]
  exact h w hw

theorem center_lower {c : ℝ} (hc : HasConstant c) : 3/π^2 ≤ c :=
  remove_width fun _ hw => center_fixed hc hw

#print axioms center_real
#print axioms center_fixed
#print axioms center_lower

end CenterWindow
