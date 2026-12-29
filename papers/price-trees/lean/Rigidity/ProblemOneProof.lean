import Rigidity.FGKCounterexample
import Rigidity.ProblemOne

/-! Event witnesses and an ordinary real limit test for FGK. -/
namespace Rigidity
open Finset Filter Real
open scoped Classical Topology

theorem indexedEvent_iff {k : ℕ} {c D : ℝ} {A : Finset ℕ} (hD : 0 ≤ D)
    (hA : A ⊆ ambient D) : indexedEvent k c D A ↔ fgkEvent k c D A := by
  constructor
  · rintro ⟨U,s,hin,hU⟩
    refine ⟨univ.image U,s,by simp [card_image_of_injective _ hin],?_⟩
    intro V hV
    obtain ⟨j,_,rfl⟩ := mem_image.mp hV
    refine ⟨fun n hn => ?_,(hU j).2⟩
    obtain ⟨ha,hb,_⟩ := (hU j).1 n hn
    exact mem_filter.mpr ⟨ha,hb⟩
  · rintro ⟨L,s,hL,hs⟩
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := Fin k) (β := ↥L)
      (by simpa using hL)
    refine ⟨fun j => (e j).val,s,fun _ _ eq => e.injective (Subtype.ext eq),fun j => ?_⟩
    obtain ⟨hj,hj'⟩ := hs _ (e j).property
    refine ⟨fun n hn => ?_,hj'⟩
    obtain ⟨ha,hb⟩ := mem_filter.mp (hj hn)
    exact ⟨ha,hb,(Nat.cast_le.mpr (mem_Icc.mp (hA ha)).2).trans (Nat.floor_le hD)⟩

theorem indexedProb_eq (k : ℕ) (c : ℝ) :
    (fun D : ℝ => logProb D (indexedEvent k c D)) =ᶠ[atTop]
      (fun D : ℝ => logProb D (fgkEvent k c D)) := by
  filter_upwards [eventually_ge_atTop 0] with D hD
  exact le_antisymm (logProb_mono fun _ hA => (indexedEvent_iff hD hA).mp)
    (logProb_mono fun _ hA => (indexedEvent_iff hD hA).mpr)

theorem indexedBeta_eq (k : ℕ) : indexedBeta k = beta k := by
  unfold indexedBeta beta fgkGood
  congr 1
  ext c
  simp only [Set.mem_ofPred_eq, tendsto_congr' (indexedProb_eq k c)]

/-- Success at the stated endpoint, stronger than membership in the closure
of the admissible exponents. Each k is fixed before taking D to infinity. -/
theorem indexed_success {k : ℕ} (hk : 2 ≤ k) :
    Tendsto (fun D : ℝ => logProb D
      (indexedEvent k ((1751/40000:ℝ) * (k:ℝ)^(-(76/27:ℝ))) D)) atTop (𝓝 1) := by
  obtain ⟨T,hT,hK⟩ := cut_for_every_k hk
  have h := (tree_to_fgk (cut_realization _ T hT)).2
  rw [tendsto_congr' (indexedProb_eq k _)]
  refine logProb_transfer ?_ h
  have e : freezeRatio * (1/2 * (k:ℝ)^(-(76/27:ℝ))) =
      1751/40000 * (k:ℝ)^(-(76/27:ℝ)) := by unfold freezeRatio; ring
  rw [e]
  exact Eventually.of_forall fun _ _ _ => equalSums_mono hK (Subset.refl _)

theorem indexed_real_gap : ∀ᶠ k : ℕ in atTop,
    0.355 < log k / log (1 / indexedBeta k) := by
  have h : ((0.355:ℝ) : EReal) < liminf growthRatio atTop :=
    lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr (by norm_num)) zeta_lower.1
  filter_upwards [eventually_lt_of_lt_liminf h,eventually_ge_atTop (2:ℕ)] with k he hk
  obtain ⟨hl,hu⟩ := beta_regular hk
  unfold growthRatio at he
  rw [ite_eq_right (not_or.mpr ⟨not_lt.mpr hk,hl.ne'⟩),ite_eq_right hu.ne,
    EReal.coe_lt_coe_iff] at he
  rwa [indexedBeta_eq]

theorem fgk_not_real_limit {x : ℝ} (hx : rootEquation x) :
    ¬ Tendsto (fun k : ℕ => log k / log (1 / indexedBeta k)) atTop
      (𝓝 (log 2 / log (2 / x))) := by
  intro h
  have h' : 0.355 ≤ etaFGK x := ge_of_tendsto h (indexed_real_gap.mono fun _ he => he.le)
  linarith [eta_lt_354 hx]

/-- Restricting the outer parameter D to integers leaves the threshold unchanged. -/
theorem beta_natural {k : ℕ} (hk : 2 ≤ k) :
    beta k = sSup {c : ℝ | c < 1 ∧
      Tendsto (fun n : ℕ => logProb n (fgkEvent k c n)) atTop (𝓝 1)} := by
  apply le_antisymm
  · have hne : {c | fgkGood k c}.Nonempty := by
      have hp := (beta_regular hk).1
      by_contra h
      rw [beta,Set.not_nonempty_iff_eq_empty.mp h,Real.sSup_empty] at hp
      exact (lt_irrefl _ hp)
    exact csSup_le_csSup ⟨1,fun _ hc => hc.1.le⟩ hne fun _ hc =>
      ⟨hc.1,hc.2.comp tendsto_natCast_atTop_atTop⟩
  refine Real.sSup_le (fun c hc => ?_) (beta_nonneg k)
  by_contra! h
  obtain ⟨b,hb,hbc⟩ := exists_between h
  have hb0 := (beta_nonneg k).trans_lt hb
  apply hb.not_ge
  apply le_csSup (s := {d | fgkGood k d}) ⟨1,fun _ hd => hd.1.le⟩
  refine ⟨hbc.trans hc.1,?_⟩
  have ht : Tendsto (fun D : ℝ => (⌊D⌋₊:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp tendsto_nat_floor_atTop
  have hg := tendsto_exp_atTop.comp ((tendsto_log_atTop.comp ht).atTop_mul_const
    (sub_pos.mpr hbc))
  have hf : Tendsto (fun D : ℝ => logProb D (fgkEvent k c ⌊D⌋₊)) atTop (𝓝 1) := by
    have he := hc.2.comp (tendsto_nat_floor_atTop (α := ℝ))
    simpa only [Function.comp_def,logProb,ambient,Nat.floor_natCast] using he
  apply logProb_transfer _ hf
  filter_upwards [eventually_gt_atTop (0:ℝ),ht.eventually (eventually_ge_atTop 1),
    hg.eventually (eventually_ge_atTop ((2:ℝ)^b))] with D hd hn he
  let n := (⌊D⌋₊:ℝ)
  have hn0 : 0 < n := zero_lt_one.trans_le hn
  have hu : (2:ℝ)^b ≤ n^(c-b) := by rw [rpow_def_of_pos hn0]; exact he
  have hp : D^b ≤ n^c := calc
    _ ≤ (2*n)^b := rpow_le_rpow hd.le (by unfold n; linarith [Nat.lt_floor_add_one D]) hb0.le
    _ = 2^b * n^b := mul_rpow (by norm_num) hn0.le
    _ ≤ n^(c-b)*n^b := mul_le_mul_of_nonneg_right hu (by positivity)
    _ = n^c := by rw [← rpow_add hn0, sub_add_cancel]
  intro A _ h'
  exact equalSums_mono le_rfl (fun i hi => by
    obtain ⟨hA,hval⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_filter.mpr ⟨hA,hp.trans hval⟩) h'

end Rigidity
