import Rigidity.SharpFlat
namespace Rigidity
open Real Finset SharpBeta
open scoped Classical
noncomputable section

variable {k : ℕ} {L : SplitRows k} {p : Prices k} {τ : Equiv.Perm (Slot k)}
  {v w u i j : Slot k}


/-- Changing one terminal price. The comparison applies to any ideal,
including a proper prefix in which just one child is activated. -/
def SharpSavingLaw (L : SplitRows k) :=
  ∀ {a b : Prices k} {A : SplitSet k} {v w : Slot k} {m : ℝ},
    tiedMonotone L a → lowerIdeal L A → directSplit L v w →
    w ∈ bottomSet L ∧ w ∈ A →
    (∀ i, i ≠ w → a i = b i) → a w = a v ∧ ratio ≤ b w/a v →
    (m = log 2 ∨ (m = 1/2 ∧ (∀ i, directSplit L v i → i = w) ∧
      ∀ i, directSplit L i v → ratio ≤ a v/a i)) →
    lowerSurplus L A a + a v * sharpSaving m (b w/a v) ≤ lowerSurplus L A b

theorem SharpRanges.mark (H : SharpRanges L τ p) (hd : directSplit L v w) :
    sharpRewardBound L w = log 2 ∨ (sharpRewardBound L w = 1/2 ∧
      (∀ i, directSplit L v i → i = w) ∧ ∀ i, directSplit L i v → ratio ≤ p v / p i) := by
  unfold sharpRewardBound
  split
  · rename_i h
    obtain ⟨u,h'⟩ := h.1
    have he := h'.1.unique hd
    subst u
    exact Or.inr ⟨rfl,h'.2,fun _ h => H.lo _ _ h⟩
  exact Or.inl rfl

theorem SharpRanges.term_nonneg (H : SharpRanges L τ p) (hk : 3 ≤ k) (hb : w ∈ bottomSet L) :
    0 ≤ sharpTerm L p w := by
  obtain ⟨v,hd⟩ := bottom_parent hk hb
  rw [sharpTerm,sharpParent_eq hd]
  refine mul_nonneg (H.pos v).le ?_
  have h := H.lo _ _ hd
  have hp := ratio_pos.trans_le h
  rcases H.mark hd with he|he
  · rw [he]
    linarith [sharp_lam_line hp,sharp_ratio_bounds.1]
  rw [he.1]
  linarith [sharp_half_line hp,sharp_ratio_bounds.1]

variable {A B : SplitSet k}

theorem SharpRanges.sum_savings (H : SharpRanges L τ p) (hk : 3 ≤ k)
    (S : SharpSeries L τ p) (hs : SharpSavingLaw L) (ha : lowerIdeal L A) (hb : B ⊆ bottomSet L) :
    lowerSurplus L A (sharpFlat L p B) + ∑ w ∈ B ∩ A, sharpTerm L p w ≤ lowerSurplus L A p := by
  induction B using Finset.induction_on with
  | empty => simp [show sharpFlat L p ∅ = p by ext; simp [sharpFlat]]
  | @insert w B hw ih =>
    have hB : B ⊆ bottomSet L := (subset_insert w B).trans hb
    have hb' := hb (mem_insert_self ..)
    have he (i) (hi : i ≠ w) : sharpFlat L p (insert w B) i = sharpFlat L p B i := by
      simp [sharpFlat,hi]
    by_cases hm : w ∈ A
    · obtain ⟨v,hd⟩ := bottom_parent hk hb'
      have hv : sharpFlat L p (insert w B) v = p v := sharpFlat_keep hb hd.1
      have hw' : sharpFlat L p B w = p w := by simp [sharpFlat,hw]
      have h := hs (m:=sharpRewardBound L w) (H.flat S hb).1 ha hd ⟨hb',hm⟩ he
        (by rw [hv,hw']; exact ⟨by simp [sharpFlat,sharpParent_eq hd],H.lo _ _ hd⟩) (by
          rw [hv]
          rcases H.mark hd with h|⟨h₁,h₂,h₃⟩
          · exact Or.inl h
          exact Or.inr ⟨h₁,h₂,fun j hj => by rw [sharpFlat_keep hb hj.1];exact h₃ j hj⟩)
      rw [hw',hv] at h
      rw [insert_inter_of_mem hm,sum_insert (by simp [hw]),sharpTerm,sharpParent_eq hd]
      linarith only [h,ih hB]
    have hA : insert w B ∩ A = B ∩ A := by ext i; simp; grind
    rw [hA,lowerSurplus_congr (fun i (hi : i ∈ A) => he i (by rintro rfl; contradiction))]
    exact ih hB

end
end Rigidity
