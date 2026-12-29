import Rigidity.Positions

/-! Pivots in ordered whole-cell samples. We expose all positions outside
a linearly independent family and reserve disjoint pools of fresh labels
for the distinguished positions. The product bound is uniform in the
number of unexposed lists, including the empty pivot family. -/

namespace Rigidity
open Finset
open scoped Classical
noncomputable section

variable {S B : Finset ℕ} {c : ℕ → ℕ} {d : ℕ}

/-- A single injection assigns disjoint pools to all potential pivots in
a cell. There is no ordering constraint on the choices within a pool. -/
private theorem position_pools_one (P : Type) [Fintype P] (W : Finset ℕ) (m : ℝ)
    (h : Fintype.card P * ⌈m⌉₊ ≤ W.card) :
    ∃ T : P → Finset ℕ, (∀ p, m ≤ (T p).card ∧ T p ⊆ W) ∧
      ∀ p q z, z ∈ T p → z ∈ T q → p = q := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (α := P × Fin ⌈m⌉₊) (β := ↥W) (by simpa using h)
  let f (p : P) (i : Fin ⌈m⌉₊) := (e (p,i)).val
  have hi (p q : P) (i j : Fin ⌈m⌉₊) (he : f p i = f q j) :
      (p,i) = (q,j) := e.injective (Subtype.ext he)
  refine ⟨fun p => univ.image (f p),fun p => ⟨?_,?_⟩,?_⟩
  · have hf : Function.Injective (f p) := fun i j he => congrArg Prod.snd (hi p p i j he)
    rw [card_image_of_injective _ hf,card_univ,Fintype.card_fin]
    exact Nat.le_ceil m
  · exact image_subset_iff.mpr fun i _ => (e (p,i)).property
  · intro p q z hz hz'
    obtain ⟨i,_,ei⟩ := mem_image.mp hz
    obtain ⟨j,_,ej⟩ := mem_image.mp hz'
    exact congrArg Prod.fst (hi p q _ _ (ei.trans ej.symm))

private theorem position_pools (a : Positions S B c) (hb : B ⊆ S)
    (J : Finset ↥B) (hd : J.card ≤ d)
    (M : ℕ → ℝ) (hm : ∀ i ∈ S, 0 < M (c i))
    (hsize : ∀ i ∈ S, (B.card:ℝ) + (d+1:ℝ)*(M (c i)+1) ≤
      ((S.filter fun z => c z = c i).card:ℝ)) :
    ∃ T : ↥J → Finset ℕ, (∀ p, M (c p.val.val) ≤ (T p).card) ∧
      (∀ p z, z ∈ T p → z ∈ S ∧ c z = c p.val.val ∧ z ∉ placed a) ∧
      ∀ p q z, z ∈ T p → z ∈ T q → p = q := by
  let W (g : ℕ) := (S.filter fun z => c z = g) \ placed a
  have hcard : (placed a).card ≤ B.card := by
    unfold placed
    exact card_image_le.trans (by simp)
  have cap (i : ℕ) (hi : i ∈ S) : Fintype.card ↥J * ⌈M (c i)⌉₊ ≤ (W (c i)).card := by
    rw [Fintype.card_coe]
    have ht : (J.card:ℝ) ≤ (d:ℝ) + 1 := by
      exact le_trans (by exact_mod_cast hd : (J.card:ℝ) ≤ d) (by linarith)
    have he := mul_le_mul ht (Nat.ceil_lt_add_one (hm i hi).le).le
      (Nat.cast_nonneg _) (by positivity)
    have hn : B.card + J.card * ⌈M (c i)⌉₊ ≤ (S.filter fun z => c z = c i).card := by
      exact_mod_cast (add_le_add_right he (B.card:ℝ)).trans (hsize i hi)
    apply le_trans _ (le_card_sdiff (placed a) _)
    omega
  have pool (g : ℕ) : ∃ R : ↥J → Finset ℕ, (∃ i ∈ S, c i = g) →
      (∀ p, M g ≤ (R p).card ∧ R p ⊆ W g) ∧
      ∀ p q z, z ∈ R p → z ∈ R q → p = q := by
    by_cases hg : ∃ i ∈ S, c i = g
    · obtain ⟨i,hi,rfl⟩ := hg
      obtain ⟨R,hR⟩ := position_pools_one ↥J _ _ (cap i hi)
      exact ⟨R,fun _ => hR⟩
    · exact ⟨fun _ => ∅,fun e => (hg e).elim⟩
  choose R hR using pool
  let g (p : ↥J) := c p.val.val
  have h (p : ↥J) := hR (g p) ⟨p.val.val,hb p.val.property,rfl⟩
  have hd' (p : ↥J) (z : ℕ) (hz : z ∈ R (g p) p) :
      z ∈ S ∧ c z = g p ∧ z ∉ placed a := by
    obtain ⟨hu,hv⟩ := mem_sdiff.mp (((h p).1 p).2 hz)
    exact ⟨(mem_filter.mp hu).1,(mem_filter.mp hu).2,hv⟩
  refine ⟨fun p => R (g p) p,fun p => ((h p).1 p).1,hd',?_⟩
  intro p q z hp hq
  have e : g q = g p := (hd' q z hq).2.1.symm.trans (hd' p z hp).2.1
  change z ∈ R (g q) q at hq
  rw [e] at hq
  exact (h p).2 p q z hp hq

private def pivotOutside (J : Finset ↥B) (a : Positions S B c) (p : ↥(Jᶜ)) :=
  (a.val p.val).val

private def pivotLabel (J : Finset ↥B) (a : Positions S B c) (p : ↥J) :=
  (a.val p.val).val

private theorem pivot_replace (a : Positions S B c) (J : Finset ↥B)
    (T : ↥J → Finset ℕ)
    (ht : ∀ p z, z ∈ T p → z ∈ S ∧ c z = c p.val.val ∧ z ∉ placed a)
    (hu : ∀ p q z, z ∈ T p → z ∈ T q → p = q)
    (f : (p : ↥J) → ↥(T p)) :
    ∃ b : Positions S B c, pivotOutside J b = pivotOutside J a ∧
      ∀ p, pivotLabel J b p = (f p).val := by
  let g (p : ↥J) : ↥S := ⟨(f p).val,(ht p _ (f p).property).1⟩
  let b (p : ↥B) := if h : p ∈ J then g ⟨p,h⟩ else a.val p
  have hg : Function.Injective g := by
    intro p q h
    have he : (f p).val = (f q).val := congrArg Subtype.val h
    exact hu p q (f p).val (f p).property (he.symm ▸ (f q).property)
  have hn (p : ↥J) (q : ↥B) : g p ≠ a.val q := by
    intro e
    apply (ht p _ (f p).property).2.2
    exact mem_image.mpr ⟨q,mem_univ _,congrArg Subtype.val e.symm⟩
  have hi : Function.Injective b := by
    intro i j
    unfold b
    split
    · split
      · exact fun e => congrArg Subtype.val (hg e)
      · exact fun e => (hn _ _ e).elim
    · split
      · exact fun e => (hn _ _ e.symm).elim
      · exact fun e => a.property.1 e
  have hc (p : ↥B) : c (b p).val = c p.val := by
    unfold b
    split
    next hp => exact (ht ⟨p,hp⟩ _ (f ⟨p,hp⟩).property).2.1
    exact a.property.2 p
  refine ⟨⟨b,hi,hc⟩,?_,?_⟩
  · funext p
    simp [pivotOutside,b,mem_compl.mp p.property]
  · intro p
    simp [pivotLabel,b,p.property,g]

private theorem position_parts (a : Positions S B c) (J : Finset ↥B) :
    Disjoint (univ.image (pivotOutside J a)) (univ.image (pivotLabel J a)) ∧
    placed a = univ.image (pivotOutside J a) ∪ univ.image (pivotLabel J a) := by
  constructor
  · apply disjoint_left.mpr
    intro z hz hz'
    obtain ⟨p,_,ep⟩ := mem_image.mp hz
    obtain ⟨q,_,eq⟩ := mem_image.mp hz'
    have he : p.val = q.val := a.property.1 (Subtype.ext (ep.trans eq.symm))
    exact (mem_compl.mp p.property) (he.symm ▸ q.property)
  · ext z
    constructor
    · intro hz
      obtain ⟨p,_,hp⟩ := mem_image.mp hz
      by_cases hm : p ∈ J
      · exact mem_union_right _ (mem_image.mpr ⟨⟨p,hm⟩,mem_univ _,hp⟩)
      · exact mem_union_left _ (mem_image.mpr ⟨⟨p,mem_compl.mpr hm⟩,mem_univ _,hp⟩)
    · intro hz
      rcases mem_union.mp hz with h | h
      · obtain ⟨p,_,hp⟩ := mem_image.mp h
        exact mem_image.mpr ⟨p.val,mem_univ _,hp⟩
      · obtain ⟨p,_,hp⟩ := mem_image.mp h
        exact mem_image.mpr ⟨p.val,mem_univ _,hp⟩

private theorem position_unique (cols : ↥B → Fin d → ℚ)
    (E : Positions S B c → Prop)
    (he : ∀ a, E a → ∑ p : ↥B, ((a.val p).val : ℚ) • cols p = 0)
    (J : Finset ↥B) (hi : LinearIndependent ℚ (fun p : ↥J => cols p.val)) :
    ∀ a b, E a → E b → pivotOutside J a = pivotOutside J b → a = b := by
  let rhs (o : ↥(Jᶜ) → ℕ) := -(∑ i : ↥(Jᶜ), (o i : ℚ) • cols i.val)
  refine independent_pivot_unique (pivotOutside J) (pivotLabel J) ?_ _ hi rhs E ?_
  · intro a b ho hp
    apply Subtype.ext
    funext i
    apply Subtype.ext
    by_cases h : i ∈ J
    · exact congrFun hp ⟨i,h⟩
    · exact congrFun ho ⟨i,mem_compl.mpr h⟩
  · intro a ha
    have h := he a ha
    rw [← sum_add_sum_compl J,
      sum_subtype J (fun _ => Iff.rfl),sum_subtype (Jᶜ) (fun _ => Iff.rfl)] at h
    exact eq_neg_of_add_eq_zero_left h

/-- For any event implying the linear collision, the conditional
probability is bounded by one factor per independent position. -/
theorem position_pivot {S B : Finset ℕ} {c : ℕ → ℕ} {d : ℕ}
    (w : HistoryLaw (Positions S B c)) (hw : ∀ a, w.mass a = positionWeight a)
    (hs : ∀ z ∈ S, 1 < z) (hb : B ⊆ S) (cols : ↥B → Fin d → ℚ)
    (E : Positions S B c → Prop)
    (he : ∀ a, E a → ∑ p : ↥B, ((a.val p).val : ℚ) • cols p = 0)
    (J : Finset ↥B) (hi : LinearIndependent ℚ (fun p : ↥J => cols p.val))
    (K : ℝ) (hk : 0 ≤ K)
    (hcomp : ∀ i ∈ S, ∀ j ∈ S, c i = c j → (i:ℝ)-1 ≤ K*((j:ℝ)-1))
    (M : ℕ → ℝ) (hm : ∀ i ∈ S, 0 < M (c i))
    (hsize : ∀ i ∈ S, (B.card:ℝ) + (d+1:ℝ)*(M (c i)+1) ≤
      ((S.filter fun z => c z = c i).card:ℝ)) :
    pivotControl w E (∏ p : ↥J, K / M (c p.val.val)) := by
  have h0 : 0 ≤ positionMass S B c := by
    refine sum_nonneg fun a _ => mul_nonneg (prod_nonneg fun _ _ => by positivity)
      (prod_nonneg fun z hz => ?_)
    have h1 : (1:ℝ) ≤ z := (Nat.one_lt_cast.mpr (hs z (mem_sdiff.mp hz).1)).le
    have hh := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1) h1
    exact sub_nonneg.mpr (by simpa using hh)
  have hj (a : Positions S B c) : Function.Injective (pivotLabel J a) :=
    fun _ _ e => Subtype.ext (a.property.1 (Subtype.ext e))
  obtain ⟨factor,hf,hfact⟩ := history_outside_weight hs w placed placed_subset (pivotOutside J)
    (fun o => univ.image o) (pivotLabel J) hj (fun a => (position_parts a J).1)
    (fun a => (position_parts a J).2) (inv_nonneg.mpr h0)
    (fun a => by rw [hw,positionWeight,div_eq_mul_inv,mul_comm])
  refine pivotControl_of_pools w E (pivotOutside J) (pivotLabel J)
    (fun a p => hs _ (a.val p.val).property) (position_unique cols E he J hi)
    factor hf hfact (fun _ => K) (fun p => M (c p.val.val))
    (fun _ => hk) (fun p => hm _ (hb p.val.property)) ?_ ?_ le_rfl
  · intro a b _ p
    exact hcomp _ (b.val p.val).property _ (a.val p.val).property
      ((b.property.2 p.val).trans (a.property.2 p.val).symm)
  · intro a _
    have hd : J.card ≤ d := by simpa using hi.fintype_card_le_finrank
    obtain ⟨T,hT,hmem,hu⟩ := position_pools a hb J hd M hm hsize
    exact ⟨T,hT,pivot_replace a J T hmem hu⟩

end
end Rigidity
