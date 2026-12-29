import CenterSeparate

/-! The large-prime contribution multiplies the unknown leading constant
itself. Absorb it after first passing to the limit at each fixed width. -/
open Filter Topology Finset Real
noncomputable section
namespace CenterWindow

lemma cofactor_large {t v w : ℝ} {p : ℕ} (hp : p ∈ large (t+w) (2*t-v)) :
    exp v ≤ cut t / p := by
  have hp0 : (0:ℝ) < p := by exact_mod_cast (large_iff.mp hp).1.pos
  rw [cut_eq,le_div_iff₀ hp0,mul_comm,← le_div_iff₀ (exp_pos v),← exp_sub]
  exact (log_le_iff_le_exp hp0).mp (large_iff.mp hp).2.2

lemma share_le {t v w : ℝ} (ht : 0 < t) (hw : 0 ≤ w) (hv : 0 ≤ v)
    (hv' : v < 2*t) {p : ℕ} (hp : p ∈ large (t+w) (2*t-v)) :
    share (2*t-v) p * (cut t * log (cut t)) ≤ (cut t / p) * log (cut t / p) := by
  have hp0 : (0:ℝ) < p := by exact_mod_cast (large_iff.mp hp).1.pos
  have hl := (add_pos_of_pos_of_nonneg ht hw).trans (large_iff.mp hp).2.1
  have hg : 0 < 2*t-v := sub_pos.mpr hv'
  have hq := cut_pos t
  rw [share,log_div hq.ne' hp0.ne',log_cut]
  have h : 1/(2*t) ≤ 1/(2*t-v) := one_div_le_one_div_of_le hg (sub_le_self _ hv)
  apply (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (sub_le_sub_left h (1/log p)) (div_nonneg hl.le hp0.le))
    (by positivity : 0 ≤ cut t * (2*t))).trans
  exact le_of_eq (by field_simp)

lemma sampled {w v t r : ℝ} (hr : 0 ≤ r) (hw : 2 ≤ w) (hv : 0 < v)
    (ht : w + v ≤ t)
    (h : ∀ x : ℝ, exp v ≤ x → r ≤ squareSum w x / (x * log x)) :
    budget w t + r * gain (t+w) (2*t-v) ≤ squareSum w (cut t) / (cut t * log (cut t)) := by
  have ht0 : 0 < t := by linarith
  have hw0 : 0 ≤ w := by linarith
  have hq := cut_pos t
  have hlog : 0 < log (cut t) := by rw [log_cut]; positivity
  have ha : 0 < t+w := by linarith
  have hab : t+w ≤ 2*t-v := by linarith
  rw [le_div_iff₀ (by positivity),add_mul]
  apply le_trans _ (separate hw0 t (2*t-v))
  apply add_le_add (center_real hw (by linarith))
  apply (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (prime_share ha hab) hr)
    (mul_pos hq hlog).le).trans
  rw [primeShare,Finset.mul_sum,Finset.sum_mul]
  refine sum_le_sum fun p hp => ?_
  have hm := cofactor_large hp
  have h1 := (one_lt_exp_iff.mpr hv).trans_le hm
  have h2 := log_pos h1
  have he := (le_div_iff₀ (mul_pos (zero_lt_one.trans h1) h2)).mp (h _ hm)
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left (share_le ht0 hw0 hv.le (by linarith) hp) hr).trans he

lemma with_gain {c r w : ℝ} (hc : HasConstant c) (hr : 0 < r) (hrc : r < c) (hw : 2 ≤ w) :
    (3/π^2)*(w-2)^2 ≤ w^2 * (c-r*(log 2-1/2)) := by
  have hw0 : 0 < w := by linarith
  have H := hc w hw0
  obtain ⟨X,hX⟩ := eventually_atTop.mp (H.eventually_const_lt
    (mul_lt_mul_of_pos_left hrc (by positivity : 0 < w^2)))
  obtain ⟨v,hv,hv'⟩ := ((eventually_gt_atTop (0:ℝ)).and
    (tendsto_exp_atTop.eventually (eventually_ge_atTop X))).exists
  have h : ∀ x : ℝ, exp v ≤ x → w^2*r ≤ squareSum w x / (x * log x) :=
    fun x hx => (hX x (hv'.trans hx)).le
  have e := (budget_limit w).add ((gain_limit w v).const_mul (w^2*r))
  have t : (3/π^2)*(w-2)^2 + w^2*r*(log 2-1/2) ≤ w^2*c := by
    apply le_of_tendsto_of_tendsto e (H.comp cut_grows)
    filter_upwards [eventually_ge_atTop (w+v)] with t ht
    exact sampled (by positivity) hw hv ht h
  rw [mul_sub,← mul_assoc]
  exact le_sub_iff_add_le.mpr t

/-- Universal improvement, using only the common real-cutoff limit. -/
theorem improved {c : ℝ} (hc : HasConstant c) :
    3/(π^2*(3/2-log 2)) ≤ c := by
  have hc0 := (show 0 < 3/π^2 by positivity).trans_le (center_lower hc)
  have hg : 0 < 3/2-log 2 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have g : Tendsto (fun u : ℝ => u) atTop atTop := tendsto_id
  have h := (g.const_div_atTop 1).const_sub c
  rw [sub_zero] at h
  have h' := (h.mul_const (log 2-1/2)).const_sub c
  have e : 3/π^2 ≤ c - c*(log 2-1/2) := by
    apply ge_of_tendsto h'
    filter_upwards [eventually_gt_atTop (0:ℝ), h.eventually_const_lt hc0] with u hu hr
    exact remove_width fun _ hw => with_gain hc hr (sub_lt_self _ (by positivity)) hw
  rw [← div_div,div_le_iff₀ hg]
  linarith only [e]

#print axioms sampled
#print axioms with_gain
#print axioms improved

end CenterWindow
