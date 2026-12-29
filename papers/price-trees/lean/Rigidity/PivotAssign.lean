import Rigidity.PivotCode

/-! Assign a graded basis of differences to the code slots. Ties are broken
by the original position, so a pivot with grade g precedes the dimension
limit of the row space at g even if several pivots have grade g. -/

namespace Rigidity
open Finset Module Submodule
open scoped Classical
noncomputable section

variable {k r : ℕ} {F : EntropyFlag k r} {L : SplitRows k} {b τ δ D E : ℝ}
  {S B : Finset ℕ} {N : Fin (k-1) → ℕ}

private theorem pivot_slots {J : Finset ↥B} (g : ↥J → ℕ) (v : ↥J → Fin (k-1) → ℚ)
    (hi : LinearIndependent ℚ v) (m : ↥J → ℕ)
    (hm : ∀ p, m p ≤ k-1)
    (hv : ∀ p q, g p ≤ g q → v q ∈ firstAxes (k-1) (m p)) :
    ∃ e : ↥J ↪ Fin (k-1), ∀ p, (e p).val < m p := by
  let before (p q : ↥J) := g p < g q ∨ g p = g q ∧ q.val.val < p.val.val
  let earlier (p : ↥J) := univ.filter fun q => before p q
  have lt (p q : ↥J) (h : before p q) : (earlier q).card < (earlier p).card := by
    apply card_lt_card
    have hs : earlier q ⊆ earlier p := by
      intro t ht
      exact mem_filter.mpr ⟨mem_univ _,by
        have ht' := (mem_filter.mp ht).2
        unfold before at h ht' ⊢
        omega⟩
    exact (ssubset_iff_of_subset hs).mpr ⟨q,mem_filter.mpr ⟨mem_univ _,h⟩,by
      simp [earlier,before]⟩
  have bound (p : ↥J) : (earlier p).card < m p := by
    let T := univ.filter fun q => g p ≤ g q
    have hs : earlier p ⊆ T := by
      intro t ht
      have ht' := (mem_filter.mp ht).2
      exact mem_filter.mpr ⟨mem_univ _,by unfold before at ht'; omega⟩
    have ht : earlier p ⊂ T := (ssubset_iff_of_subset hs).mpr
      ⟨p,mem_filter.mpr ⟨mem_univ _,le_rfl⟩,by simp [earlier,before]⟩
    let U := firstAxes (k-1) (m p)
    let f : ↥T → ↥U := fun q => ⟨v q.val,hv p q.val (mem_filter.mp q.property).2⟩
    have hf : LinearIndependent ℚ f :=
      LinearIndependent.of_comp U.subtype (hi.comp (fun q : ↥T => q.val) Subtype.val_injective)
    have hcard := hf.fintype_card_le_finrank
    rw [Fintype.card_coe,show finrank ℚ U = m p from firstAxes_rank (hm p)] at hcard
    exact (card_lt_card ht).trans_le hcard
  refine ⟨⟨fun p => ⟨(earlier p).card,(bound p).trans_le (hm p)⟩,?_⟩,bound⟩
  intro p q he
  have h : (earlier p).card = (earlier q).card := congrArg Fin.val he
  apply Subtype.ext
  apply Subtype.ext
  have h₁ : ¬before p q := fun hp => (lt p q hp).ne h.symm
  have h₂ : ¬before q p := fun hp => (lt q p hp).ne h
  unfold before at h₁ h₂
  omega

theorem assign_pivots (R : CellBands F L b τ δ D S N E) (hb : B ⊆ S) (x y : GridMarks k B)
    (hx : ∀ p : ↥B, liftBits (x p) ∈ F.V (R.stage (R.c p.val)))
    (hy : ∀ p : ↥B, liftBits (y p) ∈ F.V (R.stage (R.c p.val))) :
    ∃ (J : Finset ↥B) (h : PivotCode R),
      LinearIndependent ℚ (fun p : ↥J => markDiff L x y p.val) ∧
      (∑ i, (h.a i:ℝ)) = (∑ p : ↥J, (R.c p.val.val : ℝ)) ∧
      ∀ p : ↥B, markDiff L x y p ∈ codeSpan h (R.c p.val) := by
  obtain ⟨J,_,hi,hspan⟩ := pivot_basis univ (fun p : ↥B => R.c p.val) (markDiff L x y)
  let g (p : ↥J) := R.c p.val.val
  let v (p : ↥J) := markDiff L x y p.val
  let z (p : ↥J) := (x p.val,y p.val)
  let m (p : ↥J) := R.n (R.stage (g p))
  have hz (p : ↥J) : pivotVec L (z p) = v p := by
    rw [pivotVec,map_sub]
    rfl
  have hv (p q : ↥J) (h : g p ≤ g q) : v q ∈ firstAxes (k-1) (m p) := by
    have hs : liftBits (y q.val) - liftBits (x q.val) ∈ F.V (R.stage (g p)) :=
      F.growing.monotone (R.grades h) (Submodule.sub_mem _ (hy q.val) (hx q.val))
    rw [R.spaces,rowSpace_read] at hs
    rw [← hz]
    exact hs
  obtain ⟨e,he⟩ := pivot_slots g v hi m (fun p => R.dimensions _) hv
  let a := Function.extend e g (fun _ => 0)
  let letters := Function.extend e z (fun _ => (fun _ => false,fun _ => false))
  have hit (p : ↥J) : a (e p) = g p := e.injective.extend_apply _ _ p
  have absent (i) (hi : i ∉ Set.range e) : a i = 0 := Function.extend_apply' _ _ i hi
  have read (p : ↥J) : pivotVec L (letters (e p)) = v p := by
    rw [show letters (e p) = z p from e.injective.extend_apply _ _ p,hz]
  have bound (i) : a i ≤ R.high i := by
    by_cases h : i ∈ Set.range e
    · obtain ⟨p,rfl⟩ := h
      rw [hit]
      have hp := (R.live _ (hb p.val.property)).2.2
      exact ((R.atCell _ _ hp).2.2 (e p)).mp (he p)
    rw [absent _ h]
    exact Nat.zero_le _
  have allowed (i) (h : 0 < a i) :
      pivotVec L (letters i) ∈ firstAxes (k-1) (R.n (R.stage (a i))) := by
    have hmem : i ∈ Set.range e := by
      by_contra h'
      exact h.ne (absent _ h').symm
    obtain ⟨p,rfl⟩ := hmem
    rw [hit,read]
    exact hv p p le_rfl
  refine ⟨J,⟨a,letters,bound,allowed⟩,hi,?_,?_⟩
  · exact (Fintype.sum_of_injective e e.injective (fun p => (g p:ℝ)) (fun i => (a i:ℝ))
      (fun i h => by rw [absent i h,Nat.cast_zero])
      (fun p => by rw [hit])).symm
  intro p
  refine span_mono ?_ (hspan p (mem_univ _))
  rintro _ ⟨q,⟨hq,hg⟩,rfl⟩
  let t : ↥J := ⟨q,hq⟩
  exact ⟨e t,show R.c p.val ≤ a (e t) from (hit t).symm ▸ hg,read t⟩
end
end Rigidity
