import Rigidity.FGK
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Exact finite law and the two endpoint conventions. -/
namespace Rigidity
open Finset Filter Real
open scoped Classical Topology

theorem atomWeight_nonneg (D : ℝ) (A : Finset ℕ) : 0 ≤ atomWeight (ambient D) A := by
  apply mul_nonneg
  · exact prod_nonneg (fun _ _ => by positivity)
  apply prod_nonneg
  intro i hi
  have him := (mem_Icc.mp (mem_sdiff.mp hi).1).1
  exact sub_nonneg.mpr (one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1)
    (show (1:ℝ) ≤ i by exact_mod_cast him) |>.trans (by norm_num))

theorem atomWeight_total (S : Finset ℕ) : ∑ A ∈ S.powerset, atomWeight S A = 1 := by
  unfold atomWeight
  rw [← Finset.prod_add (fun i : ℕ => (1:ℝ)/i) (fun i => 1-(1:ℝ)/i)]
  simp

theorem logProb_mono {D : ℝ} {E F : Finset ℕ → Prop} (h : ∀ A ⊆ ambient D, E A → F A) :
    logProb D E ≤ logProb D F := by
  apply sum_le_sum
  intro A hA
  have ha := atomWeight_nonneg D A
  by_cases he : E A
  · simp [he, h A (mem_powerset.mp hA) he]
  · simp only [ite_eq_right he]
    split <;> simp [ha]

theorem logProb_le_one (D : ℝ) (E : Finset ℕ → Prop) : logProb D E ≤ 1 := by
  refine le_trans ?_ (atomWeight_total (ambient D)).le
  apply sum_le_sum
  intro A _
  split
  · exact le_rfl
  exact atomWeight_nonneg D A

theorem logProb_transfer {E F : ℝ → Finset ℕ → Prop}
    (h : ∀ᶠ D in atTop, ∀ A ⊆ ambient D, E D A → F D A)
    (he : Tendsto (fun D => logProb D (E D)) atTop (𝓝 1)) :
    Tendsto (fun D => logProb D (F D)) atTop (𝓝 1) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' he tendsto_const_nhds
    (h.mono fun _ hi => logProb_mono hi) (Eventually.of_forall fun _ => logProb_le_one _ _)

theorem equalSums_mono {k l : ℕ} {B C : Finset ℕ} (hk : k ≤ l) (hs : B ⊆ C)
    (h : equalSums l B) : equalSums k C := by
  obtain ⟨L,s,hL,he⟩ := h
  exact ⟨L,s,hk.trans hL,fun U hu => ⟨(he U hu).1.trans hs,(he U hu).2⟩⟩

theorem tree_to_fgk {k : ℕ} {c : ℝ} (hc : treeGood k c) : fgkGood k c := by
  refine ⟨hc.2.1,logProb_transfer ?_ hc.2.2⟩
  exact Eventually.of_forall fun _ _ _ =>
    equalSums_mono le_rfl (fun _ hi => by
      obtain ⟨ha,hb⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨ha,hb.le⟩)

theorem fgk_to_tree {k : ℕ} {b c : ℝ} (hb : 0 < b) (hbc : b < c)
    (hc : fgkGood k c) : treeGood k b := by
  refine ⟨hb, hbc.trans hc.1, logProb_transfer ?_ hc.2⟩
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with D hd
  intro A _
  exact equalSums_mono le_rfl (fun _ hi => by
    obtain ⟨ha,hb⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨ha,(rpow_lt_rpow_of_exponent_lt hd hbc).trans_le hb⟩)

theorem beta_nonneg (k : ℕ) : 0 ≤ beta k := by
  by_cases h : ∃ c, fgkGood k c ∧ c ≤ 0
  · obtain ⟨c,hc,_⟩ := h
    have hz : fgkGood k 0 := by
      refine ⟨zero_lt_one,logProb_transfer ?_ hc.2⟩
      refine Eventually.of_forall fun D A hA => equalSums_mono le_rfl ?_
      intro i hi
      have hi' := (mem_filter.mp hi).1
      refine mem_filter.mpr ⟨hi', ?_⟩
      rw [Real.rpow_zero]
      exact_mod_cast (mem_Icc.mp (hA hi')).1
    exact le_csSup (s := {c | fgkGood k c}) ⟨1,fun _ hb => hb.1.le⟩ hz
  exact Real.sSup_nonneg fun c hc => le_of_not_ge (fun h' => h ⟨c,hc,h'⟩)

theorem beta_le_one (k : ℕ) : beta k ≤ 1 :=
  Real.sSup_le (fun _ h => h.1.le) zero_le_one

theorem treeBeta_eq_beta (k : ℕ) : treeBeta k = beta k := by
  have hn : 0 ≤ treeBeta k := Real.sSup_nonneg fun _ h => h.1.le
  apply le_antisymm
  · refine Real.sSup_le (fun c hc => ?_) (beta_nonneg k)
    exact le_csSup (s := {c | fgkGood k c}) ⟨1,fun _ h => h.1.le⟩ (tree_to_fgk hc)
  refine Real.sSup_le (fun c hc => ?_) hn
  by_contra! h
  obtain ⟨b,hl,hr⟩ := exists_between h
  exact hl.not_ge (le_csSup (s := {c | treeGood k c}) ⟨1,fun _ hb => hb.2.1.le⟩
    (fgk_to_tree (hn.trans_lt hl) hr hc))

theorem beta_antitone : Antitone beta := by
  intro k l hkl
  refine Real.sSup_le (fun c hc => ?_) (beta_nonneg k)
  apply le_csSup (s := {c | fgkGood k c}) ⟨1,fun _ h => h.1.le⟩
  exact ⟨hc.1,logProb_transfer (Eventually.of_forall fun _ _ _ =>
    equalSums_mono hkl (Subset.refl _)) hc.2⟩

end Rigidity
