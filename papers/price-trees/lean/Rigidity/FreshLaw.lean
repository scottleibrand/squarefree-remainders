import Rigidity.CreditProof

/-! Independence of fresh windows in the exact finite logarithmic law.
The pattern family can depend on the old sample and patterns need
only force the required event, regardless of all other labels. -/
namespace Rigidity
open Finset
open scoped Classical

noncomputable def finiteLaw (T : Finset ℕ) (E : Finset ℕ → Prop) : ℝ :=
  ∑ A ∈ T.powerset, if E A then atomWeight T A else 0

theorem finite_nonneg {D : ℝ} {T : Finset ℕ} (ht : T ⊆ ambient D) (A : Finset ℕ) :
    0 ≤ atomWeight T A := by
  apply mul_nonneg
  · exact prod_nonneg (fun _ _ => by positivity)
  apply prod_nonneg
  intro i hi
  have hm := (mem_Icc.mp (ht (mem_sdiff.mp hi).1)).1
  exact sub_nonneg.mpr (one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1)
    (show (1:ℝ) ≤ i by exact_mod_cast hm) |>.trans (by norm_num))

private theorem restrict_left {S T B C : Finset ℕ} (hb : B ⊆ S) (hc : C ⊆ T \ S) :
    (B ∪ C) ∩ S = B := by
  ext i
  simp only [mem_inter, mem_union]
  exact ⟨fun h => h.1.resolve_right (fun hi => (mem_sdiff.mp (hc hi)).2 h.2),
    fun hi => ⟨Or.inl hi,hb hi⟩⟩

private theorem weight_split {S T B C : Finset ℕ} (hs : S ⊆ T)
    (hb : B ⊆ S) (hc : C ⊆ T \ S) :
    atomWeight T (B ∪ C) = atomWeight S B * atomWeight (T \ S) C := by
  have hd : Disjoint B C :=
    disjoint_of_subset_left hb (disjoint_of_subset_right hc disjoint_sdiff)
  have he : T \ (B ∪ C) = (S \ B) ∪ ((T \ S) \ C) := by
    ext i
    simp only [mem_sdiff,mem_union]
    constructor
    · rintro ⟨hi,h⟩
      by_cases hm : i ∈ S
      · exact Or.inl ⟨hm,fun e => h (.inl e)⟩
      · exact Or.inr ⟨⟨hi,hm⟩,fun e => h (.inr e)⟩
    · rintro (⟨hi,h⟩|⟨⟨hi,hm⟩,h⟩)
      · exact ⟨hs hi,fun e => (mem_sdiff.mp (hc (e.resolve_left h))).2 hi⟩
      · exact ⟨hi,fun e => hm (hb (e.resolve_right h))⟩
  have hf : Disjoint (S \ B) ((T \ S) \ C) :=
    disjoint_of_subset_left sdiff_subset (disjoint_of_subset_right sdiff_subset disjoint_sdiff)
  unfold atomWeight
  rw [prod_union hd,he,prod_union hf]
  ring

theorem law_split {S T : Finset ℕ} (hs : S ⊆ T) (F : Finset ℕ → Prop) :
    finiteLaw T F =
      ∑ B ∈ S.powerset, atomWeight S B * finiteLaw (T \ S) (fun C => F (B ∪ C)) := by
  unfold finiteLaw
  simp_rw [mul_sum]
  rw [← sum_product']
  symm
  refine sum_bij' (fun p _ => p.1 ∪ p.2) (fun A _ => (A ∩ S, A \ S)) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    obtain ⟨hb,hc⟩ := mem_product.mp hp
    exact mem_powerset.mpr (union_subset ((mem_powerset.mp hb).trans hs)
      ((mem_powerset.mp hc).trans sdiff_subset))
  · intro A ha
    refine mem_product.mpr ⟨mem_powerset.mpr inter_subset_right,mem_powerset.mpr ?_⟩
    intro i hi
    exact mem_sdiff.mpr ⟨mem_powerset.mp ha (mem_sdiff.mp hi).1,(mem_sdiff.mp hi).2⟩
  · intro p hp
    obtain ⟨hb,hc⟩ := mem_product.mp hp
    have h := mem_powerset.mp hb
    have h' := mem_powerset.mp hc
    apply Prod.ext
    · exact restrict_left h h'
    · change (p.1 ∪ p.2) \ S = p.2
      ext i
      simp only [mem_sdiff,mem_union]
      exact ⟨fun hi => hi.1.resolve_left (fun e => hi.2 (h e)),
        fun hi => ⟨Or.inr hi,(mem_sdiff.mp (h' hi)).2⟩⟩
  · intro A _
    exact (union_comm _ _).trans (sdiff_union_inter A S)
  · intro p hp
    obtain ⟨hb,hc⟩ := mem_product.mp hp
    rw [weight_split hs (mem_powerset.mp hb) (mem_powerset.mp hc)]
    split <;> simp

theorem law_restrict {S T : Finset ℕ} (hs : S ⊆ T) (E : Finset ℕ → Prop) :
    finiteLaw T (fun A => E (A ∩ S)) = finiteLaw S E := by
  rw [law_split hs]
  unfold finiteLaw
  apply sum_congr rfl
  intro B hb
  have he : (∑ C ∈ (T \ S).powerset,
      if E ((B ∪ C) ∩ S) then atomWeight (T \ S) C else 0) =
      ∑ C ∈ (T \ S).powerset, if E B then atomWeight (T \ S) C else 0 := by
    apply sum_congr rfl
    intro C hc
    rw [restrict_left (mem_powerset.mp hb) (mem_powerset.mp hc)]
  rw [he]
  by_cases h : E B <;> simp [h, atomWeight_total]

private theorem finiteLaw_as_filter (W : Finset ℕ) (G : Finset ℕ → Prop) :
    finiteLaw W G = ∑ R ∈ W.powerset.filter G, atomWeight W R := by
  rw [sum_filter]
  rfl

theorem fresh_trial {D ρ : ℝ} {S W : Finset ℕ} (hs : S ⊆ ambient D)
    (hw : W ⊆ ambient D) (hd : Disjoint S W)
    (E : Finset ℕ → Prop) (F : Finset ℕ → Prop)
    (h : ∀ B ⊆ S, E B → ∃ P : Finset (Finset ℕ), P ⊆ W.powerset ∧
      ρ ≤ (∑ R ∈ P, atomWeight W R) ∧
      ∀ A ⊆ ambient D, A ∩ S = B → A ∩ W ∈ P → F A) :
    ρ * logProb D (fun A => E (A ∩ S)) ≤ logProb D F := by
  change ρ * finiteLaw (ambient D) (fun A => E (A ∩ S)) ≤ finiteLaw (ambient D) F
  rw [law_restrict hs,law_split hs]
  unfold finiteLaw
  rw [mul_sum]
  apply sum_le_sum
  intro B hb
  have hb' := mem_powerset.mp hb
  have hbn := finite_nonneg hs B
  let T := ambient D \ S
  have ht : T ⊆ ambient D := sdiff_subset
  have hw' : W ⊆ T := subset_sdiff.mpr ⟨hw,hd.symm⟩
  by_cases he : E B
  · rw [ite_eq_left he,mul_comm]
    apply mul_le_mul_of_nonneg_left _ hbn
    obtain ⟨P,hp,hr,hf⟩ := h B hb' he
    have hm : ρ ≤ finiteLaw W (fun R => R ∈ P) := by
      rw [finiteLaw_as_filter]
      convert hr using 2
      ext R
      simp only [mem_filter]
      exact ⟨And.right,fun hR => ⟨hp hR,hR⟩⟩
    rw [← law_restrict hw'] at hm
    apply hm.trans
    apply sum_le_sum
    intro C hc
    have hc' : C ⊆ T := mem_powerset.mp hc
    have hwc : (B ∪ C) ∩ W = C ∩ W := by
      ext i
      simp only [mem_inter,mem_union]
      exact ⟨fun hi => ⟨hi.1.resolve_left
        (fun e => disjoint_left.mp hd (hb' e) hi.2),hi.2⟩,
        fun hi => ⟨Or.inr hi.1,hi.2⟩⟩
    by_cases hip : C ∩ W ∈ P
    · have hfc := hf (B ∪ C) (union_subset (hb'.trans hs) (hc'.trans ht))
        (restrict_left hb' hc') (hwc ▸ hip)
      simp [hip,hfc,T]
    · rw [ite_eq_right hip]
      split
      · exact finite_nonneg ht C
      · exact le_rfl
  · rw [ite_eq_right he,mul_zero]
    apply mul_nonneg hbn
    apply sum_nonneg
    intro C _
    split
    · exact finite_nonneg ht C
    · exact le_rfl

end Rigidity
