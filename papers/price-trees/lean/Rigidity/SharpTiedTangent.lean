import Rigidity.SharpTiedPolicy

namespace Rigidity
open Real Finset Filter
open scoped Classical Topology
noncomputable section

variable {k n : ℕ} {L : SplitRows k} {p : Prices k} (C : PressCuts p)
  {U : Finset (Slot k)} {q w : BitColumn k → ℝ}

theorem tiedBest_gap (hq : q ∈ splitLaws L n) (hw : w ∈ splitLaws L n)
    {t : ℝ} (h : ∀ μ ∈ splitLaws L n, C.objective L U t μ ≤ C.objective L U t w)
    (hp : ∀ i, 0 < p i) (ht : tiedFloor p U t) :
    pressReference L U q w ∧ t * pressKL q w (pressLetters L U) ≤
      C.objective L U t w - C.objective L U t q := by
  by_cases he : U.Nonempty
  · obtain ⟨j,hj,hm⟩ := exists_min_image _ C.order he
    have hh (u) (hu : u ∈ Set.Ioo (0 : ℝ) 1) := pressMix_min C hq hw h hu hm
    have hs := pressKL_support hq.1 hw.1 (pressLetters_equiv L U)
      (M := (C.objective L U t w - C.objective L U t q)/p j)
      (fun u hu => (le_div_iff₀' (hp j)).mpr (hh u hu))
    refine ⟨⟨hw.1,hs⟩,?_⟩
    apply le_trans (mul_le_mul_of_nonneg_right (ht.2 j hj).le
      (pressKL_nonneg hq.1 hw.1 (pressLetters_equiv L U) hs))
    apply le_of_tendsto (tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi 0)
      ((tendsto_const_nhds (x := p j)).mul (pressKL_tendsto hs)))
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))] with u hu hu'
    exact hh u ⟨hu,hu'⟩
  have hu := not_nonempty_iff_eq_empty.mp he
  refine ⟨⟨hw.1,fun x _ => ?_⟩,?_⟩
  · simp [hu,blockMass,pressLetters,hw.1.2]
  have hz : pressKL q w (pressLetters L U) = 0 := by
    simp [hu,pressKL,blockMass,pressLetters,hq.1.2,hw.1.2]
  rw [hz,mul_zero]
  exact sub_nonneg.mpr (h q hq)


theorem tiedBest_exists (L : SplitRows k) (n : ℕ) :
    ∃ a : Finset (Slot k) → ℝ → BitColumn k → ℝ,
      (∀ U t, a U t ∈ splitLaws L n) ∧
      (∀ U, pressPiece L U → ∀ t, tiedFloor p U t →
        ∀ μ ∈ splitLaws L n, C.objective L U t μ ≤ C.objective L U t (a U t)) := by
  have h (U : Finset (Slot k)) (t : ℝ) := (splitLaws_compact L n).exists_isMaxOn
    (splitLaws_nonempty L n) (pressObjective_continuous C L U t).continuousOn
  choose a ha hb using h
  exact ⟨a,ha,fun U _ t _ _ hv => hb U t hv⟩

theorem tiedOpt_tangent (hp : ∀ i, 0 < p i)
    (a : Finset (Slot k) → ℝ → BitColumn k → ℝ)
    (legal : ∀ U t, a U t ∈ splitLaws L n)
    (best : ∀ U, pressPiece L U → ∀ t, tiedFloor p U t →
      ∀ μ ∈ splitLaws L n, C.objective L U t μ ≤ C.objective L U t (a U t)) :
    (∀ U, pressPiece L U → ∀ t, tiedFloor p U t →
      ∀ μ ∈ splitLaws L n, pressReference L U μ (a U t)) ∧
    (∀ U, pressPiece L U → ∀ t, tiedFloor p U t → ∀ μ ∈ splitLaws L n,
      t*pressKL μ (a U t) (pressLetters L U) ≤
        C.objective L U t (a U t) - C.objective L U t μ) := by
  exact ⟨fun U hU t ht _ hμ =>
      (tiedBest_gap C hμ (legal U t) (best U hU t ht) hp ht).1,
    fun U hU t ht _ hμ =>
      (tiedBest_gap C hμ (legal U t) (best U hU t ht) hp ht).2⟩

end
end Rigidity
