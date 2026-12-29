import Rigidity.SharpStage
import Rigidity.SharpMove
import Rigidity.SharpBetaDeleteSeries
import Rigidity.SharpThreeRatio

namespace Rigidity
open Real Finset SharpBeta
open scoped Classical
noncomputable section

variable {k : ℕ} {L : SplitRows k} {p : Prices k} {τ : Equiv.Perm (Slot k)}
  {v w u i j : Slot k}


variable {a : ℝ} {wgt : Fin k → ℝ} {j₀ : Fin k}

theorem sharp_timetable (hk : 4 ≤ k) (hc : canonicalRows L)
    (S : SharpSeries L (Equiv.refl _) p) (H : SharpRanges L (Equiv.refl _) p)
    (hs : SharpSavingLaw L) (ha : 0 < a)
    (hw : wgt ∈ probVectors (Fin k)) (hj : j₀.val = k-1) (ht : a ≤ wgt j₀)
    (hv : ∀ q, tiedMonotone L q → tiedEdge L q → 0 ≤ stagePay L q wgt) :
    a ≤ sharpUniform * beta k := by
  let q := sharpFlat L p (bottomSet L)
  let D := ∑ w ∈ bottomSet L, sharpTerm L p w
  have hd : 0 ≤ D := sum_nonneg fun _ h => H.term_nonneg (by omega) h
  have hm := H.flat S (Subset.refl _ : bottomSet L ⊆ bottomSet L)
  have hu (i : Fin k) : netPressure L i.val q +
      ∑ w ∈ bottomSet L ∩ initialSplits i, sharpTerm L p w ≤ 1 := by
    have he : lowerPrefix (Equiv.refl (Slot k)) i.val = initialSplits i := rfl
    have hg := lowerPrefix_ideal S.chronology i.val
    have hh := S.stage i.val (by omega)
    rw [he] at hh hg
    have h' := H.sum_savings (by omega) S hs hg (Subset.refl _)
    rw [hh] at h'
    have hq : netPressure L i.val q = lowerSurplus L (initialSplits i) q := by
      rw [lowerSurplus,lowerPress_initial hc,netPressure,initialSplits,sum_filter]
    rw [hq]
    exact h'.trans (by split <;> norm_num)
  have hx (i : Fin k) : netPressure L i.val q ≤ 1 := by
    exact le_trans (le_add_of_nonneg_right (sum_nonneg fun _ h =>
      H.term_nonneg (by omega) (mem_inter.mp h).1)) (hu i)
  have he : initialSplits j₀ = univ := by
    ext v
    simp [initialSplits,hj,v.isLt]
  have hj' : netPressure L j₀.val q ≤ 1-D := by
    have h := hu j₀
    rw [he,inter_univ] at h
    exact le_sub_iff_add_le.mpr h
  have hD := sharp_final_stage hw.1 hw.2 (hv q hm.1 hm.2) hx hj' ht hd
  obtain ⟨hpos,hb⟩ := sharp_move_beta (by omega) hc S
  have hC := H.total hk hc S
  apply le_trans _ (mul_le_mul_of_nonneg_left hb (by unfold sharpUniform; norm_num))
  rw [←mul_div_assoc,mul_one,le_div_iff₀ (by
    exact add_pos_of_pos_of_nonneg zero_lt_one (sum_nonneg fun v _ => (hpos v).le))]
  change 1 + _ ≤ sharpUniform * D at hC
  linarith only [mul_le_mul_of_nonneg_left hC ha.le,
    mul_le_mul_of_nonneg_left hD (show 0 ≤ sharpUniform by unfold sharpUniform;norm_num)]

theorem sharp_uniform_of_prices (hk : 4 ≤ k)
    (hr : ∀ (L : SplitRows k), canonicalRows L →
      ∀ p, SharpSeries L (Equiv.refl _) p → SharpRanges L (Equiv.refl _) p)
    (hs : ∀ (L : SplitRows k), canonicalRows L → SharpSavingLaw L) :
    separationThreshold k / beta k ≤ sharpUniform := by
  have hk' : 2 ≤ k := by omega
  rw [div_le_iff₀ (beta_regular hk').1]
  apply csSup_le (s:=separationTimes k) (Set.insert_nonempty ..)
  intro a ha
  rcases ha with rfl|⟨ha,r,F,hf,hA⟩
  · exact mul_nonneg (by unfold sharpUniform;norm_num) (beta_regular hk').1.le
  obtain ⟨L,w,j,hc,hw,hj,ht,hv⟩ := tied_comparison hk' hf hA
  obtain ⟨p,S⟩ := sharpSeries_exists hk' hc (τ:=Equiv.refl _) (fun _ _ h => h.1)
  exact sharp_timetable hk hc S (hr L hc p S) (hs L hc) ha hw hj ht hv

theorem sharp_from_uniform (h : ∀ k : ℕ, 4 ≤ k →
    separationThreshold k / beta k ≤ sharpUniform) : sharpSeparation := by
  have strict (k : ℕ) (hk : 2 ≤ k) (he : k ≠ 3) :
      separationThreshold k / beta k < sharpFactor := by
    have hq : sharpUniform < sharpFactor := by linarith [sharp_gap]
    rcases eq_or_ne k 2 with rfl|hn
    · exact sharp_two_gap.trans_lt hq
    exact (h k (by omega)).trans_lt hq
  refine ⟨fun _ hk => (beta_regular hk).1,⟨⟨3,by decide,sharpThreeRatio.symm⟩,?_⟩,?_⟩
  · rintro _ ⟨k,hk,rfl⟩
    rcases eq_or_ne k 3 with rfl|he
    · exact sharpThreeRatio.le
    exact (strict k hk he).le
  intro k hk
  constructor
  · exact fun he => by_contra fun hne => (strict k hk hne).ne he
  rintro rfl
  exact sharpThreeRatio

end
end Rigidity
