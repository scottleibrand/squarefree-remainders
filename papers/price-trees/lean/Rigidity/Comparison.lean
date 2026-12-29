import Rigidity.NecProof
import Rigidity.ChargeCollapse
import Rigidity.Minimax

namespace Rigidity
open Finset
open scoped Classical
noncomputable section
variable {k : ℕ}

variable {r : ℕ}

theorem chargedEntropy_weak {F : EntropyFlag k r} {b : ℝ} (hb : chargedEntropy F b) :
    weakEntropy F := by
  intro W hW
  rw [entropySurplus_zero F W b,mul_sub]
  linarith [hb.2.2.2 W hW, mul_nonneg hb.1 (cosetEntropy_nonneg F W (Fin.last r))]

theorem weakEntropy_charge {F : EntropyFlag k r} {a : ℝ} (hf : weakEntropy F)
    (ha : separatesBy F a) : chargedEntropy F 0 := by
  refine ⟨le_rfl,(F.timeRange _).1,?_,fun W hW => by rw [zero_mul]; exact hf W hW⟩
  obtain ⟨u,_,hu⟩ := ha
  intro i j h
  obtain ⟨x,hx,e⟩ := hu i j h
  exact ⟨x,F.growing.monotone (Fin.le_last u) hx,e⟩

theorem charged_below_beta (h : entropyNecessity k) {b : ℝ} (hb : 0 < b)
    (hlt : b < beta k) : ∃ r : ℕ, ∃ F : EntropyFlag k r, chargedEntropy F b := by
  by_contra e
  exact hlt.not_ge (Real.sSup_le (fun c hc => le_of_not_gt fun hbc =>
    e (h b c hb hbc hc)) hb.le)

theorem entropy_necessity (hk : 2 ≤ k) : entropyNecessity k :=
  entropyNecessity_of_loose (loose_necessity hk)

theorem beta_le_threshold (hk : 2 ≤ k) : beta k ≤ separationThreshold k := by
  by_contra! hlt
  obtain ⟨b,hb,hb'⟩ := exists_between hlt
  obtain ⟨r,F,hF⟩ := charged_below_beta (entropy_necessity hk)
    ((separationThreshold_mem_unit k).1.trans_lt hb) hb'
  have hm : b ∈ separationTimes k :=
    Set.mem_insert_of_mem _ ⟨(separationThreshold_mem_unit k).1.trans_lt hb,r,F,
      chargedEntropy_weak hF,Fin.last r,hF.2.1.le,hF.2.2.1⟩
  exact hb.not_ge (le_csSup ⟨1,separationTimes_bounded k⟩ hm)

def shrinkFlag (F : EntropyFlag k r) (a : ℝ) (h : a ∈ Set.Ioo (0 : ℝ) 1) : EntropyFlag k r :=
  { F with
    time := fun i => a * F.time i
    timeRange := fun i => ⟨mul_pos h.1 (F.timeRange i).1,
      (mul_le_of_le_one_right h.1.le (F.timeRange i).2).trans h.2.le⟩
    descending := fun _ _ hi => mul_lt_mul_of_pos_left (F.descending hi) h.1 }

theorem shrink_strict {F : EntropyFlag k r} {b a : ℝ} (h : a ∈ Set.Ioo (0 : ℝ) 1)
    (hf : strictEntropy F b) : strictEntropy (shrinkFlag F a h) (a*b) := by
  refine ⟨mul_pos h.1 hf.1,mul_lt_mul_of_pos_left hf.2.1 h.1,fun W hw hp => ?_⟩
  have e (i) : stageLength (shrinkFlag F a h) (a*b) i = a * stageLength F b i := by
    unfold stageLength
    split <;> exact (mul_sub _ _ _).symm
  unfold entropySurplus
  simp only [e,mul_assoc,← mul_sum]
  exact mul_lt_mul_of_pos_left (hf.2.2 W hw hp) h.1

theorem prefix_separating_top {L : SplitRows k} {F : EntropyFlag k r}
    (hp : prefixRows L F.V) (hs : separatesRows (F.V (Fin.last r))) :
    F.V (Fin.last r) = ⊤ := by
  obtain ⟨n,hn⟩ := hp
  refine top_unique fun x _ => (hn _ _).mpr fun i hi => ?_
  have h : L.left i ≠ L.right i := fun e => by
    have ef := L.first i
    rw [e,L.second] at ef
    contradiction
  obtain ⟨y,hy,ne⟩ := hs _ _ h
  exact (ne ((hn _ _).mp hy i hi)).elim

theorem strictSplit_le_beta (hk : 2 ≤ k) {b : ℝ} (hb : b ∈ strictSplitEndpoints k) :
    b ≤ beta k := by
  obtain ⟨r,F,L,hp,hf,hs⟩ := hb
  by_contra! h
  obtain ⟨u,hu,hbu⟩ := exists_between h
  have ha : u / b ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨div_pos ((beta_nonneg k).trans_lt hu) hf.1,(div_lt_one hf.1).mpr hbu⟩
  have ht := tree_transfer hk (shrinkFlag F _ ha) L hp
    ⟨shrink_strict ha hf,lt_of_le_of_lt
      (mul_le_of_le_one_right ha.1.le (F.timeRange 0).2) ha.2,prefix_separating_top hp hs⟩
  rw [div_mul_cancel₀ _ hf.1.ne'] at ht
  exact hu.not_ge (le_csSup (s := {c | fgkGood k c}) ⟨1,fun _ h => h.1.le⟩ (tree_to_fgk ht))

theorem program_le_beta (hk : 2 ≤ k) (hr : pressureRecovery k)
    {L : SplitRows k} {w : Fin k → ℝ} {b : ℝ} (hc : canonicalRows L) (hp : splitProgram L w b) :
    b ≤ beta k := by
  by_contra! h
  obtain ⟨u,hu,hu'⟩ := exists_between h
  obtain ⟨x,hx,hux⟩ := hr L w b u hc hp ((beta_nonneg k).trans_lt hu) hu'
  exact (hu.trans hux).not_ge (strictSplit_le_beta hk hx)

theorem threshold_le_beta_of_pressure (hk : 2 ≤ k) (he : pressureUpper k)
    (hr : pressureRecovery k) (hd : priceDelay k) : separationThreshold k ≤ 100 * beta k := by
  refine csSup_le ⟨0,Set.mem_insert _ _⟩ ?_
  intro a ha
  rcases Set.mem_insert_iff.mp ha with rfl | ⟨ha,r,F,hF,h⟩
  · exact mul_nonneg (by norm_num) (beta_nonneg k)
  obtain ⟨L,w,hc,hp,ht⟩ := he r F 0 a (weakEntropy_charge hF h) h
  obtain ⟨M,z,hm,hz⟩ := hd L w a hc hp ha ht
  linarith [program_le_beta hk hr hm hz]

theorem program_of_lt_beta (hk : 2 ≤ k) (he : pressureUpper k)
    {b : ℝ} (hb : 0 < b) (hlt : b < beta k) :
    ∃ (L : SplitRows k) (w : Fin k → ℝ), canonicalRows L ∧ splitProgram L w b := by
  obtain ⟨r,F,hF⟩ := charged_below_beta (entropy_necessity hk) hb hlt
  obtain ⟨L,w,hc,hp,_⟩ := he r F b b hF ⟨Fin.last r,hF.2.1.le,hF.2.2.1⟩
  exact ⟨L,w,hc,hp⟩

theorem finite_trees (k : ℕ) : Finite (SplitRows k) := by
  refine Finite.of_injective (fun L : SplitRows k => (L.left,L.right,L.bit)) ?_
  intro x y h
  cases x; cases y
  simp only [Prod.mk.injEq] at h
  obtain ⟨rfl,rfl,rfl⟩ := h
  rfl

theorem optimal_tree (hk : 2 ≤ k) (he : pressureUpper k) (hr : pressureRecovery k) :
    IsGreatest (treeEndpoint '' {L : SplitRows k | canonicalRows L}) (beta k) := by
  have : Finite (SplitRows k) := finite_trees k
  obtain ⟨b,hb,hb'⟩ := exists_between (beta_regular hk).1
  obtain ⟨L,w,hc,_⟩ := program_of_lt_beta hk he hb hb'
  let S := treeEndpoint '' {L : SplitRows k | canonicalRows L}
  let x := sSup S
  have hgreat : IsGreatest S x :=
    ((Set.toFinite _).image _).isCompact.isGreatest_sSup ⟨_,L,hc,rfl⟩
  have hx := hgreat.1
  have hmax := hgreat.2
  have hu : x ≤ beta k := by
    obtain ⟨M,hm,e⟩ := hx
    change treeEndpoint M = x at e
    rw [← e]
    have ht : 0 ≤ treeEndpoint M :=
      div_nonneg (treeValue_nonneg M hk) (by linarith [treeValue_nonneg M hk])
    obtain ⟨z,hz⟩ := (program_iff_endpoint M hk ht).mpr le_rfl
    exact program_le_beta hk hr hm hz
  have hd : beta k ≤ x := by
    by_contra! h
    obtain ⟨u,hu,hu'⟩ := exists_between (max_lt (beta_regular hk).1 h)
    obtain ⟨M,z,hm,hz⟩ := program_of_lt_beta hk he (lt_of_le_of_lt (le_max_left ..) hu) hu'
    exact (lt_of_le_of_lt (le_max_right ..) hu).not_ge
      (((program_iff_endpoint M hk hz.1).mp ⟨z,hz⟩).trans (hmax ⟨M,hm,rfl⟩))
  rw [hd.antisymm hu]
  exact ⟨hx,hmax⟩

theorem fixedMultiplicity_of_pressure (hk : 2 ≤ k) (he : pressureUpper k)
    (hr : pressureRecovery k) : fixedMultiplicity k := by
  have hg := optimal_tree hk he hr
  obtain ⟨L,hc,hl⟩ := hg.1
  have hb := (beta_regular hk).1
  obtain ⟨w,hw⟩ := (program_iff_endpoint L hk hb.le).mpr hl.ge
  refine ⟨le_antisymm ?_ (Real.sSup_le (fun _ => strictSplit_le_beta hk) hb.le),?_,hg⟩
  · by_contra! h
    obtain ⟨u,hu,hu'⟩ := exists_between (max_lt hb h)
    obtain ⟨x,hx,hux⟩ := hr L w _ u hc hw ((le_max_left ..).trans_lt hu) hu'
    exact ((le_max_right ..).trans_lt (hu.trans hux)).not_ge
      (le_csSup ⟨beta k,fun _ => strictSplit_le_beta hk⟩ hx)
  · symm
    apply IsGreatest.csSup_eq
    refine ⟨⟨hb,L,w,hc,hw⟩,?_⟩
    rintro b ⟨_,M,z,hm,hz⟩
    exact program_le_beta hk hr hm hz

end
end Rigidity
