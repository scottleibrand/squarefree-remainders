import BoxGrowth
import BoxTent

namespace Protected
open Real Finset Filter
open scoped Topology
noncomputable section

def scale (K : ℝ) (q : ℕ) := if 4*K ≤ log q then K/log q else 1/4

lemma scale_ok {K : ℝ} (hk : 0 < K) (q : ℕ) :
    0 < scale K q ∧ 4 * scale K q ≤ 1 := by
  unfold scale
  split
  next g =>
    have lg : 0 < log q := by linarith
    rw [←mul_div_assoc,div_le_iff₀ lg]
    constructor
    · positivity
    · linarith
  norm_num

theorem reaches {K : ℝ} (hk : 0 < K) :
    ∀ᶠ q : ℕ in atTop, scale K q * log q = K := by
  have g : Tendsto (fun n : ℕ => log n) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [g.eventually (eventually_ge_atTop (4*K))] with q h
  rw [scale,ite_eq_left h,div_mul_cancel₀ _ (show log (q:ℝ) ≠ 0 by linarith)]

lemma second_launch {b K : ℝ} (hb : Budget b) (hk : 0 < K) :
    ∀ᶠ q : ℕ in atTop, exp (scale K q * (log q - b*(q-1:ℝ))) ≤ 1 / q := by
  have g : Tendsto (fun n : ℕ => log n ^ 2 / ((n:ℝ)-1)) atTop (𝓝 0) := by
    simpa [Function.comp_def,sub_eq_add_neg] using
      (tendsto_pow_log_div_mul_add_atTop 1 (-1) 2 one_ne_zero).comp
        (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [eventually_ge_atTop 3, reaches hk,
    g.eventually (ge_mem_nhds (mul_pos hk hb.decay_pos))] with q hq z t
  have pp : 1 < (q:ℝ) := by exact_mod_cast (show 1 < q by omega)
  have qp : 0 < (q:ℝ) := by linarith
  have sq := (div_le_iff₀ (sub_pos.mpr pp)).mp t
  rw [one_div,←exp_log qp,log_exp,←exp_neg,exp_le_exp]
  apply le_of_mul_le_mul_left _ (log_pos pp)
  rw [mul_left_comm,←mul_assoc,z,exp_log qp]
  have neg := mul_le_mul_of_nonneg_left (log_gap hq b) hk.le
  unfold decay at sq
  linarith

theorem launch_bound {b K : ℝ} (hb : Budget b) (hk : 0 < K) :
    ∀ᶠ q : ℕ in atTop, launch b (scale K q) q ≤ 2 * exp (K-log q) := by
  filter_upwards [eventually_ge_atTop 3, reaches hk, second_launch hb hk,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (2*exp K))] with q hq z u h
  have pos : 0 < (q:ℝ) := by exact_mod_cast (show 0 < q by omega)
  have eq : rate b (scale K q) q = exp (K-log q) := by
    rw [rate,z,max_eq_left]
    rw [exp_sub,exp_log pos]
    exact u.trans (div_le_div_of_nonneg_right (one_le_exp_iff.mpr hk.le) pos.le)
  have bound : exp (K-log q) ≤ 1/2 := by
    rw [exp_sub,exp_log pos,div_le_div_iff₀ pos (by norm_num)]
    linarith
  rw [launch,eq,mul_comm (2:ℝ)]
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  rw [←one_div,div_le_iff₀ (by linarith : 0 < 1-exp (K-log q))]
  linarith

theorem width_bound {K : ℝ} (hk : 0 < K) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ q : ℕ in atTop, width (scale K q) ≤ B * exp (log q/8) := by
  have l := log_pos (by norm_num : (1:ℝ) < 2)
  refine ⟨2*(1 + 8/(K*log 2)),by positivity,?_⟩
  filter_upwards [reaches hk] with q h
  have sp := (scale_ok hk q).1
  refine (width_le sp).trans ?_
  have e : 1 / (scale K q * log 2) = log q / (K*log 2) := by
    field_simp
    linarith
  rw [e]
  have a := add_one_le_exp (log q/8)
  have c : 1 ≤ exp (log q/8) := by
    apply one_le_exp_iff.mpr
    exact div_nonneg (log_natCast_nonneg q) (by norm_num)
  have z := div_le_div_of_nonneg_right (show log q ≤ 8 * exp (log q/8) by linarith) (mul_pos hk l).le
  rw [←div_mul_eq_mul_div] at z
  linarith

#print axioms launch_bound
#print axioms width_bound
end
end Protected
