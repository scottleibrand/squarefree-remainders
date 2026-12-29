import Rigidity.Recovery

namespace Rigidity
open Finset
open scoped Classical
noncomputable section
variable {k : ℕ}

variable {r : ℕ} {F : EntropyFlag k r} {b : ℝ}

theorem below_beta_tree (hb : 0 < b) (hlt : b < beta k) : treeGood k b := by
  by_contra h
  exact hlt.not_ge (Real.sSup_le (fun _ hc => le_of_not_gt fun he =>
    h (fgk_to_tree hb he hc)) hb.le)

theorem strict_charge_room (hf : separatingStrictEntropy F b) :
    ∃ d, b < d ∧ chargedEntropy F d := by
  let last := Fin.last r
  let gap W := flagPayment F W b - flagPrice F W b
  let bill W := cosetEntropy F W last
  have hg : (Set.range gap).Finite := by
    refine (((flag_pairs_finite F b).image (fun x => x.2-x.1))).subset ?_
    rintro _ ⟨W,rfl⟩
    exact ⟨_,⟨W,rfl⟩,rfl⟩
  have he : (Set.range bill).Finite := by
    refine (Set.finite_range (partitionEntropy (F.law last))).subset ?_
    rintro _ ⟨W,rfl⟩
    exact ⟨_,rfl⟩
  let room (z : ℝ × ℝ) := if 0 < z.1 then z.1/(|z.2|+1) else 1
  have hp (z) : 0 < room z := by
    unfold room; split <;> positivity
  let T := (hg.prod he).toFinset
  have ht (W) : (gap W,bill W) ∈ T :=
    ((hg.prod he).mem_toFinset).mpr ⟨Set.mem_range_self W,Set.mem_range_self W⟩
  obtain ⟨q,_,hq⟩ := T.exists_min_image room ⟨_,ht F.V⟩
  obtain ⟨d,hd,hu⟩ := exists_between (lt_min hf.1.2.1 (lt_add_of_pos_right b (hp q)))
  refine ⟨d,hd,(hf.1.1.trans hd).le,(lt_min_iff.mp hu).1,hf.2,fun W hw => ?_⟩
  by_cases h : ∃ i, 0 < rankCost F W i
  · have hpos : 0 < gap W := sub_pos.mpr (flagPrice_lt_payment hf.1 hw h)
    have hr : d-b ≤ room (gap W,bill W) :=
      (by linarith [(lt_min_iff.mp hu).2] : d-b ≤ room q).trans (hq _ (ht W))
    simp only [room,hpos,↓reduceIte] at hr
    have hpay := (le_div_iff₀ (by positivity : 0 < |bill W|+1)).mp hr
    have hbound : (d-b)*bill W ≤ gap W :=
      le_trans (mul_le_mul_of_nonneg_left
        ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one)) (sub_nonneg.mpr hd.le)) hpay
    unfold gap bill last flagPayment flagPrice at hbound
    have e := (entropySurplus_zero F W b).symm.trans (entropySurplus_zero F W d)
    simp only [entropySurplus,mul_sub,sum_sub_distrib] at e ⊢
    linarith only [e,hbound]
  have hz (i) : rankCost F W i = 0 :=
    le_antisymm (le_of_not_gt fun h' => h ⟨i,h'⟩) (Nat.cast_nonneg _)
  simp only [hz,mul_zero,entropySurplus,sub_zero]
  apply sum_nonneg
  intro i _
  refine mul_nonneg (sub_nonneg.mpr ?_) (cosetEntropy_nonneg ..)
  split
  · exact (F.descending (show i < _ from Nat.lt_succ_self i.val)).le
  exact (lt_min_iff.mp hu).1.le.trans (F.descending.antitone (Fin.le_last i))

theorem separating_lt_beta_of_pressure (hk : 2 ≤ k) (he : pressureUpper k)
    (hf : separatingStrictEntropy F b) : b < beta k := by
  obtain ⟨d,hd,h⟩ := strict_charge_room hf
  obtain ⟨L,w,hc,hp,_⟩ := he r F d d h ⟨_,h.2.1.le,hf.2⟩
  exact hd.trans_le (program_le_beta hk (pressure_recovery hk) hc hp)

theorem strict_range_of_pressure (hk : 2 ≤ k) (he : pressureUpper k) :
    strictSplitEndpoints k = Set.Ioo (0:ℝ) (beta k) := by
  ext b
  constructor
  · rintro ⟨m,G,L,_,hs,hf⟩
    exact ⟨hs.1,separating_lt_beta_of_pressure hk he ⟨hs,hf⟩⟩
  rintro ⟨hb,hb'⟩
  obtain ⟨d,hd,hd'⟩ := exists_between hb'
  obtain ⟨L,w,hc,hp⟩ := program_of_lt_beta hk he (hb.trans hd) hd'
  exact program_strict hk hc hp hb hd

theorem conversion_of_pressure (hk : 2 ≤ k) (he : pressureUpper k) :
    flagConversion k 100 := by
  refine ⟨hk,by norm_num,?_⟩
  intro r F a hf hs u hu hu'
  have hm : a ∈ separationTimes k := Set.mem_insert_of_mem _ ⟨by linarith,r,F,hf,hs⟩
  have ha : a ≤ separationThreshold k := le_csSup ⟨1,separationTimes_bounded k⟩ hm
  have h := threshold_le_beta_of_pressure hk he (pressure_recovery hk) (price_delay hk)
  obtain ⟨b,hb,hb'⟩ := exists_between (show u < beta k by linarith)
  obtain ⟨m,G,_,_,hg,hg'⟩ := (show b ∈ strictSplitEndpoints k by
    rw [strict_range_of_pressure hk he]; exact ⟨hu.trans hb,hb'⟩)
  exact ⟨m,G,b,hb,hg,hg'⟩

theorem strict_transfer_of_pressure (hk : 2 ≤ k) (he : pressureUpper k) :
    strictFlagTransfer k :=
  ⟨hk,fun _ _ _ hs => tree_to_fgk (below_beta_tree hs.1.1
    (separating_lt_beta_of_pressure hk he hs))⟩

end
end Rigidity
