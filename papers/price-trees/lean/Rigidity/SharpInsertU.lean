import Rigidity.SharpInsertFrame
namespace Rigidity
open Finset Real SharpBeta
open scoped Classical
noncomputable section
variable {k : ℕ} {L : SplitRows k} {p q b g : Prices k} {A B : SplitSet k}
  {τ : Equiv.Perm (Slot k)} {v w : Slot k} {n : ℕ}
variable {c : Prices k} {T : SplitSet k} {u : Slot k} {x : BitColumn k}


def sharpQ := log (2 / (exp 1 - 1))

theorem sharpQ_pos : 0 < sharpQ := by unfold sharpQ; linarith [precise_q.1]
theorem sharpU_mul : sharpU * sharpQ = log 2 := div_mul_cancel₀ _ sharpQ_pos.ne'
theorem sharpRatio_mul : ratio * sharpQ = log 3 - log 2 := by
  change log (3/2) / sharpQ * sharpQ = _
  rw [div_mul_cancel₀ _ sharpQ_pos.ne',
    log_div (by norm_num : (3:ℝ) ≠ 0) (by norm_num : (2:ℝ) ≠ 0)]

theorem sharpGain_neg {r m : ℝ} (hr : 0 < r) (h : r * sharpQ < m) :
    sharpGain r m < 0 := by
  rw [mul_comm,←lt_div_iff₀ hr,sharpQ,log_lt_iff_lt_exp (by
    have : 0 < exp 1 - 1 := by linarith [exp_one_gt_d9]
    positivity),div_lt_iff₀ (by linarith [exp_one_gt_d9])] at h
  rw [sharpGain,sub_neg,mul_comm,←lt_div_iff₀ hr,sub_lt_iff_lt_add,
    log_lt_iff_lt_exp (by positivity),exp_add]
  linarith

theorem sharpGain_pos {r m : ℝ} (hr : 0 < r) (h : m < r * sharpQ) :
    0 < sharpGain r m := by
  rw [mul_comm,←div_lt_iff₀ hr,sharpQ,lt_log_iff_exp_lt (by
    have : 0 < exp 1 - 1 := by linarith [exp_one_gt_d9]
    positivity),lt_div_iff₀ (by linarith [exp_one_gt_d9])] at h
  rw [sharpGain,sub_pos,mul_comm,←div_lt_iff₀ hr,lt_sub_iff_add_lt,
    lt_log_iff_exp_lt (by positivity),exp_add]
  linarith

theorem sharpGain_nonneg {r m : ℝ} (hr : 0 < r) (h : m ≤ r * sharpQ) :
    0 ≤ sharpGain r m := by
  have ht : m / r ≤ sharpQ := (div_le_iff₀ hr).mpr (by rwa [mul_comm])
  have hu := exp_le_exp.mpr ht
  have : 0 < exp 1 - 1 := by linarith [exp_one_gt_d9]
  rw [sharpQ,exp_log (by positivity),le_div_iff₀ this] at hu
  rw [sharpGain,sub_nonneg,mul_comm,←div_le_iff₀ hr,le_sub_iff_add_le,
    ←exp_le_exp,exp_log (by positivity),exp_add]
  linarith

theorem SharpTrack.nonneg (h : SharpTrack L p τ A T c)
    (hp : ∀ i, 0 < p i) (hf : ∀ i j, splitAncestor L i j → p i ≤ p j) :
    0 ≤ c := by
  induction h with
  | start => exact le_rfl
  | skip _ _ ih => exact ih
  | step _ _ _ _ _ ih => exact exchNext_nonneg (hp _) (sharp_parent_le hp hf) ih

theorem SharpFrame.adv_upper (f : SharpFrame L p τ A w c) (hd : directSplit L v w) :
    sharpAdv L p B c w x ≤ p v * log 2 := by
  rw [sharpAdv,sharp_parent hd]
  refine sub_le_self _ (sum_nonneg fun i _ => ?_)
  exact ite_nonneg ((f.track.nonneg f.pos f.weak) i) le_rfl

theorem sharpU_insert (hk : 2 ≤ k) (hc : canonicalRows L) (hp : lowerCone L p)
    (ha : lowerIdeal L A) (hb : lowerIdeal L (insert w A)) (hw : w ∉ A)
    (hd : directSplit L v w) (he : p w = sharpU * p v) :
    lowerSurplus L A p ≤ lowerSurplus L (insert w A) p := by
  obtain ⟨τ,c,f⟩ := sharp_frame_cone hk hc hp ha hb hw
  refine f.gain_nonneg fun x => sharpGain_nonneg (hp.1 _) ((f.adv_upper hd).trans_eq ?_)
  rw [he,mul_right_comm,sharpU_mul,mul_comm]

end
end Rigidity
