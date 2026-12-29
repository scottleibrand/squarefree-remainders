import Rigidity.SharpInsertPath
namespace Rigidity
open Finset Real SharpBeta
open scoped Classical
noncomputable section
variable {k : ℕ} {L : SplitRows k} {p q b g : Prices k} {A B : SplitSet k}
  {τ : Equiv.Perm (Slot k)} {v w : Slot k} {n : ℕ}
variable {c : Prices k} {T : SplitSet k} {u : Slot k} {x : BitColumn k}


theorem SharpSeries.before (h : SharpSeries L τ p) (hd : directSplit L v w) :
    lowerIdeal L (sharpBefore τ w) ∧ lowerIdeal L (insert w (sharpBefore τ w)) ∧
    lowerSurplus L (insert w (sharpBefore τ w)) p = lowerSurplus L (sharpBefore τ w) p := by
  have hh : 0 < (τ w).val := Nat.zero_lt_of_lt (h.chronology _ _ hd.1)
  have he : insert w (sharpBefore τ w) = lowerPrefix τ ((τ w).val+1) := by
    rw [lowerPrefix_succ τ (τ w),Equiv.symm_apply_apply,sharpBefore]
  rw [he,sharpBefore,h.stage _ (τ w).isLt,h.stage _ (τ w).isLt.le]
  exact ⟨lowerPrefix_ideal h.chronology _,lowerPrefix_ideal h.chronology _,by simp [hh.ne']⟩

theorem SharpSeries.frame (h : SharpSeries L τ p) (hk : 2 ≤ k) (hc : canonicalRows L)
    (hd : directSplit L v w) :
    ∃ σ c, SharpFrame L p σ (sharpBefore τ w) w c := by
  obtain ⟨ha,hb,_⟩ := h.before hd
  exact sharp_frame_cone hk hc h.cone ha hb (by simp)

theorem SharpSeries.ratio (h : SharpSeries L τ p) (hk : 2 ≤ k) (hc : canonicalRows L)
    (hd : directSplit L v w) :
    SharpBeta.ratio ≤ p w / p v ∧ p w / p v ≤ sharpU := by
  obtain ⟨σ,c,f⟩ := h.frame hk hc hd
  have he := (h.before hd).2.2
  rw [le_div_iff₀ (f.pos _),div_le_iff₀ (f.pos _)]
  constructor
  · by_contra! e
    have ht := mul_lt_mul_of_pos_right e sharpQ_pos
    rw [mul_right_comm,sharpRatio_mul] at ht
    exact ne_of_lt (f.gain_neg fun _ => sharpGain_neg (f.pos _) (ht.trans_le (f.adv_lower hd))) he
  by_contra! e
  have ht := mul_lt_mul_of_pos_right e sharpQ_pos
  rw [mul_right_comm,sharpU_mul,mul_comm (log 2)] at ht
  exact ne_of_lt (f.gain_pos fun _ => sharpGain_pos (f.pos _) ((f.adv_upper hd).trans_lt ht)) he.symm

theorem SharpSeries.ratioB (h : SharpSeries L τ p) (hk : 2 ≤ k) (hc : canonicalRows L)
    (hu : directSplit L u v) (hd : directSplit L v w) :
    SharpBeta.ratio + SharpBeta.ratio * p u / (3 * p v) ≤ p w / p v := by
  obtain ⟨σ,c,f⟩ := h.frame hk hc hd
  have he := (h.before hd).2.2
  by_contra! e
  have ht : p w * sharpQ < (log 3 - log 2) * p v + (log 3 - log 2) * p u / 3 := by
    have hv := f.pos v
    have hq := mul_lt_mul_of_pos_right ((div_lt_iff₀ hv).mp e) sharpQ_pos
    have eq : SharpBeta.ratio * p u / (3 * p v) * p v = SharpBeta.ratio * p u / 3 := by
      field_simp
    rw [add_mul,eq,add_mul,mul_right_comm,sharpRatio_mul,div_mul_eq_mul_div,
      mul_right_comm SharpBeta.ratio,sharpRatio_mul] at hq
    exact hq
  exact ne_of_lt (f.gain_neg fun _ => sharpGain_neg (f.pos _) (ht.trans_le (f.adv_B hu hd))) he

end
end Rigidity
