import Rigidity.RateProduct

namespace Rigidity
open Real Filter
open scoped Topology
noncomputable section

def rate (k : ℕ) := log k / log (1 / beta k)

theorem rate_data {k : ℕ} (hk : 2 ≤ k) :
    0 < log (k:ℝ) ∧ 0 < log (1 / beta k) ∧ 0 < rate k ∧ growthRatio k = ↑(rate k) := by
  have hk' : 1 < (k:ℝ) := by exact_mod_cast (show 1 < k by omega)
  obtain ⟨hl,hu⟩ := beta_regular hk
  have hd := log_pos ((lt_div_iff₀ hl).2 (show 1 * beta k < 1 by simpa))
  refine ⟨log_pos hk',hd,div_pos (log_pos hk') hd,?_⟩
  unfold growthRatio
  rw [ite_eq_right (not_or.mpr ⟨not_lt.mpr hk,hl.ne'⟩),ite_eq_right hu.ne]
  rfl

theorem beta_powers (k m : ℕ) : beta k ^ (m+1) ≤ beta (k^(m+1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ (beta k),pow_succ k]
    exact (mul_le_mul_of_nonneg_right ih (beta_nonneg k)).trans (beta_product _ _)

theorem beta_interpolate {k : ℕ} (hk : 2 ≤ k) {n : ℕ} (hn : 1 ≤ n) :
    beta k * (n:ℝ) ^ (-(log (1/beta k) / log k)) ≤ beta n := by
  obtain ⟨m,h₁,h₂⟩ := exists_nat_pow_near hn (show 1 < k by omega)
  have hkp : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
  obtain ⟨ha,hb,_⟩ := rate_data hk
  let t := -(log (1/beta k) / log k)
  have he : (k:ℝ)^t = beta k := by
    rw [rpow_def_of_pos hkp]
    unfold t
    rw [mul_neg,mul_div_cancel₀ _ ha.ne',one_div,log_inv,neg_neg,exp_log (beta_regular hk).1]
  have hc : ((k:ℝ)^m)^t = beta k ^ m := by
    rw [← rpow_natCast_mul hkp.le,mul_comm,rpow_mul_natCast hkp.le,he]
  have hm := rpow_le_rpow_of_nonpos (pow_pos hkp m)
    (show (k:ℝ)^m ≤ (n:ℝ) by exact_mod_cast h₁) (show t ≤ 0 from neg_nonpos.mpr (div_pos hb ha).le)
  rw [hc] at hm
  apply le_trans (mul_le_mul_of_nonneg_left hm (beta_nonneg k))
  rw [← pow_succ']
  exact (beta_powers _ _).trans (beta_antitone h₂.le)

theorem rate_le_lower {k : ℕ} (hk : 2 ≤ k) : growthRatio k ≤ zetaMinus := by
  obtain ⟨ha,hb,_,he⟩ := rate_data hk
  rw [he]
  by_contra! h
  obtain ⟨x,hl,hr⟩ := exists_between h
  have hp := zeta_lower.1.trans_lt hl
  lift x to ℝ using ⟨hr.ne_top,hp.ne_bot⟩
  rw [EReal.coe_lt_coe_iff] at hr hp
  apply hl.not_ge
  apply zetaMinus_of_power (C := beta k) (a := log (1/beta k)/log k)
    (beta_regular hk).1 (by linarith)
  · rw [← mul_div_assoc,div_lt_iff₀ ha,one_mul]
    exact (lt_div_iff₀ hb).mp hr
  exact (eventually_ge_atTop (1:ℕ)).mono fun _ hn => beta_interpolate hk hn

theorem exponent_limits : zetaMinus = endpointExponent ∧ zetaPlus = endpointExponent := by
  have hlo : endpointExponent ≤ zetaMinus := iSup_le fun k => rate_le_lower k.2
  have hhi : zetaPlus ≤ endpointExponent := by
    apply limsup_le_of_le (h := ?_)
    filter_upwards [eventually_ge_atTop (2:ℕ)] with k hk
    exact le_iSup (fun j : {i : ℕ // 2 ≤ i} => growthRatio j.val) ⟨k,hk⟩
  exact ⟨le_antisymm (zeta_lower.2.trans hhi) hlo,le_antisymm hhi (hlo.trans zeta_lower.2)⟩

end
end Rigidity
