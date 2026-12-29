import Rigidity.LowerOrderPressure

namespace Rigidity
open Finset Filter
open scoped Classical Topology
noncomputable section
variable {k : ℕ} {L : SplitRows k} {p : Prices k} {A B : SplitSet k}
  {π : Equiv.Perm (Slot k)} {q : BitColumn k → ℝ} {v w : Slot k}

def lowerOrder (L : SplitRows k) (π : Equiv.Perm (Slot k)) :=
  ∀ v w, splitAncestor L v w → π v < π w

theorem lowerOrder.relabel (h : lowerOrder L π) (hc : canonicalRows L) :
    canonicalRows (permuteRows L π.symm) := by
  rintro i x hi j hj
  change L.bit x (π.symm i) = true at hi
  change L.bit x (π.symm j) = L.bit (L.left (π.symm i)) (π.symm j)
  rcases lt_or_ge (π.symm j) (π.symm i) with ha|ha
  · exact hc _ x hi _ ha
  have hb := ha.lt_of_ne (π.symm.injective.ne hj.ne')
  rw [hc.later_false hb]
  by_contra! he
  have hf : L.bit x (π.symm j) = true := by simpa using he
  have hg : splitAncestor L (π.symm i) (π.symm j) :=
    ⟨hb,fun u hu => (hc _ x hi u hu).symm.trans (hc _ x hf u (hu.trans hb))⟩
  exact hj.not_ge (by simpa using (h _ _ hg).le)

theorem lowerOrder.ancestor (h : lowerOrder L π) (hc : canonicalRows L) :
    splitAncestor (permuteRows L π.symm) (π v) (π w) ↔ splitAncestor L v w := by
  simp only [splitAncestor,permuteRows,Equiv.symm_apply_apply]
  constructor
  · rintro ⟨hp,hh⟩
    have hs (u : Slot k) (hu : u < v) (hu' : u < w) :
        L.bit (L.left v) u = L.bit (L.left w) u := by
      by_contra he
      let S := univ.filter (fun j => L.bit (L.left v) j ≠ L.bit (L.left w) j)
      have hm : u ∈ S := mem_filter.mpr ⟨mem_univ _,he⟩
      let i := S.min' ⟨u,hm⟩
      have hi := S.min'_le u hm
      have he' := (mem_filter.mp (S.min'_mem ⟨u,hm⟩)).2
      have ha : splitAncestor L i v := by
        refine ⟨hi.trans_lt hu,fun j hj => ?_⟩
        by_cases hv : L.bit (L.left v) i = true
        · exact (hc _ _ hv _ hj).symm
        have hw : L.bit (L.left w) i = true := by
          by_contra ht
          exact he' ((show L.bit (L.left v) i = false by simpa using hv).trans
            (show L.bit (L.left w) i = false by simpa using ht).symm)
        refine (hc _ _ hw _ hj).symm.trans (Eq.symm ?_)
        by_contra ht
        exact hj.not_ge (S.min'_le j (mem_filter.mpr ⟨mem_univ _,ht⟩))
      exact he' (by simpa [i] using hh (π i) (h _ _ ha))
    have hlt : v < w := by
      by_contra! ht
      rcases ht.eq_or_lt with rfl|ht
      · exact (lt_irrefl _ hp)
      exact hp.not_ge (h _ _ ⟨ht,fun u hu => (hs u (hu.trans ht) hu).symm⟩).le
    exact ⟨hlt,fun u hu => hs _ hu (hu.trans hlt)⟩
  rintro ⟨hv,he⟩
  refine ⟨h _ _ ⟨hv,he⟩,fun j hj => ?_⟩
  rcases lt_or_ge (π.symm j) v with ha|ha
  · exact he _ ha
  have hb := ha.lt_of_ne (by intro e; rw [e,π.apply_symm_apply] at hj; exact lt_irrefl _ hj)
  rw [hc.later_false hb]
  by_contra! ht
  have hh : L.bit (L.left w) (π.symm j) = true := by simpa using Ne.symm ht
  have hg : splitAncestor L v (π.symm j) :=
    ⟨hb,fun u hu => (he _ hu).trans (hc _ _ hh _ (hu.trans hb))⟩
  exact hj.not_ge (by simpa using (h _ _ hg).le)

theorem lowerOrder.direct (h : lowerOrder L π) (hc : canonicalRows L) :
    directSplit (permuteRows L π.symm) (π v) (π w) ↔ directSplit L v w := by
  simp only [directSplit,h.ancestor hc]
  refine and_congr_right fun _ => not_congr ?_
  constructor
  · rintro ⟨j,h₁,h₂⟩
    obtain ⟨i,rfl⟩ := π.surjective j
    exact ⟨i,(h.ancestor hc).mp h₁,(h.ancestor hc).mp h₂⟩
  rintro ⟨i,h₁,h₂⟩
  exact ⟨π i,(h.ancestor hc).mpr h₁,(h.ancestor hc).mpr h₂⟩

theorem lowerIdeal.prefix (ha : lowerIdeal L A) :
    ∃ π : Equiv.Perm (Slot k), lowerOrder L π ∧ ∀ i, i ∈ A ↔ (π i).val < A.card := by
  let key (i : Slot k) := toLex (if i ∈ A then (0:ℕ) else 1,i)
  have hi : Function.Injective key := fun i j h => congrArg (fun a => (ofLex a).2) h
  let s := univ.image key
  have hc : s.card = k-1 := by simp [s,card_image_of_injective _ hi]
  have h (i : Slot k) : ∃ j, key j = s.orderEmbOfFin hc i := by
    obtain ⟨j,_,hj⟩ := mem_image.mp (s.orderEmbOfFin_mem hc i)
    exact ⟨j,hj⟩
  choose v hv using h
  have hinj : Function.Injective v := fun i j h' =>
    (s.orderEmbOfFin hc).injective (by rw [←hv,←hv,h'])
  let e := Equiv.ofBijective v ⟨hinj,Finite.surjective_of_injective hinj⟩
  have hm (i j : Slot k) (hij : key i < key j) : e.symm i < e.symm j := by
    rw [← (s.orderEmbOfFin hc).lt_iff_lt,←hv,←hv]
    change key (e (e.symm i)) < key (e (e.symm j))
    simpa using hij
  have hl (i j : Slot k) (hi : i ∈ A) (hj : j ∉ A) : e.symm i < e.symm j :=
    hm i j (by simp [key,hi,hj,Prod.Lex.toLex_lt_toLex])
  refine ⟨e.symm,fun i j hij => hm i j ?_,fun i => ?_⟩
  · have hh := hij.1
    by_cases hj : j ∈ A
    · simp [key,hj,ha _ _ hij hj,Prod.Lex.toLex_lt_toLex,hh]
    by_cases hi : i ∈ A <;> simp [key,hi,hj,Prod.Lex.toLex_lt_toLex,hh]
  rw [←card_image_of_injective A e.symm.injective]
  constructor
  · intro hi
    have hs : Iic (e.symm i) ⊆ A.image e.symm := by
      intro j hj
      obtain ⟨a,rfl⟩ := e.symm.surjective j
      exact mem_image_of_mem _ (by_contra fun ht => (hl _ _ hi ht).not_ge (mem_Iic.mp hj))
    simpa [Fin.card_Iic] using card_le_card hs
  intro hi
  by_contra ht
  have hs : A.image e.symm ⊆ Iio (e.symm i) := by
    intro j hj
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hj
    exact mem_Iio.mpr (hl _ _ ha ht)
  exact hi.not_ge (by simpa [Fin.card_Iio] using card_le_card hs)


end
end Rigidity
