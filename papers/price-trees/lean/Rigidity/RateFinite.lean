import Rigidity.RateLimit
import Rigidity.RateInputs

namespace Rigidity
open Real Filter
open scoped Topology
noncomputable section

theorem threshold_pos {k : ℕ} (hk : 2 ≤ k) : 0 < separationThreshold k :=
  (beta_regular hk).1.trans_le (beta_le_threshold hk)

theorem threshold_powers (h : restrictRule) {k : ℕ} (hk : 2 ≤ k) (m : ℕ) :
    separationThreshold ((k-1)^m+1) ≤ separationThreshold k ^ m := by
  induction m with
  | zero => simpa using (separationThreshold_mem_unit 2).2
  | succ m ih =>
    have hn : 1 ≤ (k-1)^m := Nat.one_le_pow _ _ (by omega)
    have hc := h ((k-1)^m+1) k (by omega) hk
    rw [pow_succ,pow_succ]
    rw [Nat.add_sub_cancel] at hc
    exact hc.trans (mul_le_mul_of_nonneg_right ih (threshold_pos hk).le)

theorem threshold_log_bound (h : restrictRule) {k : ℕ} (hk : 2 ≤ k)
    {x : ℝ} (hx : 0 < x) (hl : (x:EReal) < zetaMinus) :
    x * -log (separationThreshold k) ≤ log ((k:ℝ)-1) := by
  by_cases he : k = 2
  · subst k
    rw [separationThreshold_two,log_one]
    norm_num
  have hk' : 1 < k-1 := by omega
  have ht := tendsto_pow_atTop_atTop_of_one_lt hk'
  have hn : Tendsto (fun m : ℕ => (k-1)^m+1) atTop atTop :=
    tendsto_atTop_mono (fun _ => Nat.le_succ _) ht
  have hcast : ((k-1:ℕ):ℝ) = (k:ℝ)-1 := by rw [Nat.cast_sub (by omega),Nat.cast_one]
  by_contra! hc
  have hg := tendsto_natCast_atTop_atTop (R := ℝ)
  have he := hg.atTop_mul_const (sub_pos.mpr hc)
  obtain ⟨m,hr,hm⟩ := ((hn.eventually (eventually_lt_of_lt_liminf hl)).and
    (he.eventually (eventually_gt_atTop (log 2)))).exists
  let n := (k-1)^m+1
  have hn0 : 1 ≤ (k-1)^m := Nat.one_le_pow _ _ (by omega)
  have hn2 : 2 ≤ n := by unfold n; omega
  obtain ⟨_,hd,_,hf⟩ := rate_data hn2
  change (x:EReal) < growthRatio n at hr
  rw [hf,EReal.coe_lt_coe_iff] at hr
  have hr' := (lt_div_iff₀ hd).mp hr
  rw [one_div,log_inv] at hr'
  have hw := log_le_log (beta_regular hn2).1
    ((beta_le_threshold hn2).trans (threshold_powers h hk m))
  rw [log_pow] at hw
  have hu : (n:ℝ) ≤ 2 * ((k-1:ℕ):ℝ)^m := by
    exact_mod_cast (show n ≤ 2 * (k-1)^m by unfold n; omega)
  have hj : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hk0 : 0 < ((k-1:ℕ):ℝ) := by exact_mod_cast (show 0 < k-1 by omega)
  have hh := log_le_log hj hu
  rw [log_mul (by norm_num) (by positivity), log_pow, hcast] at hh
  linarith [mul_le_mul_of_nonneg_left hw hx.le]

theorem exponent_finite (h : restrictRule) (ht : separationThreshold 3 < 1) :
    ∃ z, limitingExponent z := by
  obtain ⟨hm,hp⟩ := exponent_limits
  have h3 : 2 ≤ (3:ℕ) := by decide
  let a := -log (separationThreshold 3)
  have ha : 0 < a := neg_pos.mpr (log_neg (threshold_pos h3) ht)
  let b := log ((3:ℝ)-1)
  have hu : zetaMinus ≠ ⊤ := by
    intro he
    obtain ⟨x,hx⟩ := exists_gt (max 0 (b/a))
    have hc := threshold_log_bound h h3 (lt_of_le_of_lt (le_max_left _ _) hx)
      (by rw [he]; exact EReal.coe_lt_top _)
    exact (not_le.mpr (lt_of_le_of_lt (le_max_right _ _) hx)) ((le_div_iff₀ ha).2 hc)
  obtain ⟨z,hz⟩ : ∃ z : ℝ, zetaMinus = ↑z :=
    ⟨zetaMinus.toReal,(EReal.coe_toReal hu ((EReal.bot_lt_coe _).trans_le zeta_lower.1).ne').symm⟩
  have he := hm.symm.trans hz
  have hl := zeta_lower.1.trans_eq hz
  rw [EReal.coe_le_coe_iff] at hl
  refine ⟨z,by linarith,he,hp.trans he,hz,EReal.tendsto_coe.mp ?_⟩
  have hh : Tendsto growthRatio atTop (𝓝 (z:EReal)) :=
    tendsto_of_liminf_eq_limsup hz (hp.trans he)
  exact hh.congr' ((eventually_ge_atTop (2:ℕ)).mono fun _ hk => (rate_data hk).2.2.2)

end
end Rigidity
