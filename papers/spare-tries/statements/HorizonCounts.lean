import HorizonGap

namespace FuturePair.Size
open Finset ShiftGap PermanentPlateau Split.Kernel
open scoped Classical
noncomputable section
set_option maxHeartbeats 360000
set_option maxRecDepth 3500
variable {L H k n p i j : ℕ}

open Slide.Cost
variable {f : ℕ → ℕ}
lemma smallOdd (x : ℕ) (a : Allowed x) : x=3 ∨ x=5 ∨ 7 ≤ x := by
  have := a.2
  obtain ⟨t,e⟩ := a.1.odd_of_ne_two a.2.ne'
  omega

lemma injectiveLarge (lab : firstLabels L n f) (l : L ≤ 110) (S : Finset ℕ)
    (sub : S ⊆ range L) (high : ∀ i ∈ S, 7 < f i) :
    (S.image f).card = S.card := by
  apply card_image_iff.mpr
  intro i hi j hj e
  have a := mem_range.mp (sub hi)
  have b := mem_range.mp (sub hj)
  have h := (lab j b).2.1
  rw [←e] at h
  have := high i hi
  exact noRepetition (lab i a).1 (by omega) (by omega) (by omega) l i a
    (lab i a).2.1 j b h

lemma capBoth (n : ℕ) (A : Finset ℕ) (subA : A ⊆ {5,7}) :
    (A.biUnion (window 64 1 n)).card ≤ A.card+5 := by
    by_cases h : 2 ≤ A.card
    · have sub : A.biUnion (window 64 1 n) ⊆ window 64 1 n 5 ∪ window 64 1 n 7 := by
        intro i hi
        obtain ⟨q,m,w⟩ := mem_biUnion.mp hi
        have := subA m
        simp only [mem_insert,mem_singleton] at this
        rcases this with rfl|rfl
        · exact mem_union_left _ w
        exact mem_union_right _ w
      have := (card_le_card sub).trans (twoSmall n)
      omega
    have hh : ∀ p ∈ A, (window 64 1 n p).card ≤ 4 := by
      intro p hp
      have a := subA hp
      simp only [mem_insert,mem_singleton] at a
      rcases a with rfl|rfl
      · exact cap (by decide) (by unfold Allowed; decide : Allowed 5) 1 n
      exact cap (by decide) (by unfold Allowed; decide : Allowed 7) 1 n
    have z := (card_biUnion_le (s:=A) (t:=window 64 1 n)).trans (sum_le_card_nsmul A _ 4 hh)
    simp only [smul_eq_mul] at z
    omega

lemma enoughLarge (lab : firstLabels 64 n f) (on3 : 3 ∣ n) :
    59 ≤ ((range 64).image f).card := by
  let S := (range 64).image f
  obtain ⟨A,ae⟩ : ∃ A, S ∩ {5,7} = A := ⟨_,rfl⟩
  obtain ⟨R,re⟩ : ∃ R, range 64 \ A.biUnion (window 64 1 n) = R := ⟨_,rfl⟩
  have ub := capBoth n A (ae ▸ inter_subset_right)
  have sub : R ⊆ range 64 := by rw [← re]; exact sdiff_subset
  have keep (i : ℕ) (hi : i ∈ R) : f i ∈ S \ A := by
    have u := sub hi
    rw [← re] at hi
    exact mem_sdiff.mpr ⟨mem_image_of_mem _ u, fun m => (mem_sdiff.mp hi).2
      (mem_biUnion.mpr ⟨_,m,mem_filter.mpr ⟨u,(lab _ (mem_range.mp u)).2.1⟩⟩)⟩
  have high (i : ℕ) (hi : i ∈ R) : 7 < f i := by
    obtain ⟨s,out⟩ := mem_sdiff.mp (keep i hi)
    have no : f i ∉ ({5,7} : Finset ℕ) := fun m => out (ae ▸ mem_inter.mpr ⟨s,m⟩)
    simp only [mem_insert,mem_singleton] at no
    have l := smallOdd _ (lab i (mem_range.mp (sub hi))).1
    have ne : f i ≠ 3 := fun e => thirdOff lab on3 (e ▸ s)
    omega
  have card : (R.image f).card ≤ (S \ A).card := card_le_card (by
    intro q hq
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hq
    exact keep _ hi)
  rw [injectiveLarge lab (by decide) R sub high] at card
  have h := card_sdiff_add_card_eq_card (show A ⊆ S by rw [← ae];exact inter_subset_left)
  have hsub (A : Finset ℕ) : A.biUnion (window 64 1 n) ⊆ range 64 := by
    intro i hi
    obtain ⟨_,_,m⟩ := mem_biUnion.mp hi
    exact (mem_filter.mp m).1
  have rr : R.card + (A.biUnion (window 64 1 n)).card = 64 :=
    re ▸ (card_sdiff_add_card_eq_card (hsub A)).trans (card_range 64)
  change 59 ≤ S.card
  omega

theorem never63 (lab : firstLabels 64 n f) : ((range 64).image f).card ≠ 63 := by
  by_cases a : 3 ∣ n
  case neg => have := thirdOn lab a; omega
  have lo (i : ℕ) (h : i < 64) : 5 ≤ f i := by
    have ne : f i ≠ 3 := fun eq => thirdOff lab a
      (mem_image.mpr ⟨i,mem_range.mpr h,eq⟩)
    have := smallOdd _ (lab i h).1
    omega
  by_cases b : ∃ i < 64, f i = 5
  · obtain ⟨i,h,e⟩ := b
    have w := (lab i h).2.1
    rw [e] at w
    have := first_saves (d:=20) lab lo (by unfold Allowed; decide) (by decide) (by decide) w
    omega
  push Not at b
  have hi (i : ℕ) (h : i < 64) : 7 ≤ f i := by
    have := smallOdd _ (lab i h).1
    have := b i h
    have := lo i h
    omega
  by_cases c : ∃ i < 64, f i = 7
  · obtain ⟨i,h,e⟩ := c
    have w := (lab i h).2.1
    rw [e] at w
    have := first_saves (d:=21) lab hi (by unfold Allowed; decide) (by decide) (by decide) w
    omega
  push Not at c
  rw [injectiveLarge lab (by decide) _ Subset.rfl (fun i h =>
    lt_of_le_of_ne (hi i (mem_range.mp h)) (c i (mem_range.mp h)).symm),card_range]
  decide

theorem holes64 (lab : firstLabels 64 n f) :
    let z := ((range 64).image f).card
    (z ≤ 55 ∨ 59 ≤ z) ∧ z ≠ 63 := by
  refine ⟨?_,never63 lab⟩
  by_cases h : 3 ∣ n
  · exact .inr (enoughLarge lab h)
  have := thirdOn lab h
  exact .inl (by omega)
#print axioms holes64
end
end FuturePair.Size
