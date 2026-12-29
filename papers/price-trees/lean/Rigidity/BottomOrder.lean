import Rigidity.ConvAtoms

/-! Move all global bottom splits behind the other splits in chronology.
This is a single relabelling, independent of the prices. -/
namespace Rigidity
open Finset Real
open scoped Classical
noncomputable section

variable {k : ℕ} {L : SplitRows k} {v w : Slot k}

def bottomSet (L : SplitRows k) : SplitSet k :=
  univ.filter fun i => splitBottom L i univ

theorem mem_bottomSet : v ∈ bottomSet L ↔ splitBottom L v univ := by
  simp [bottomSet]

theorem ancestor_not_bottom (h : splitAncestor L v w) : v ∉ bottomSet L := by
  intro he
  obtain ⟨u,hu,hm⟩ := (univ.filter (splitAncestor L v)).exists_min_image id
    ⟨w,mem_filter.mpr ⟨mem_univ _,h⟩⟩
  refine mem_bottomSet.mp he u (mem_univ _) ⟨(mem_filter.mp hu).2,?_⟩
  rintro ⟨t,hvt,htu⟩
  exact htu.1.not_ge (hm t (mem_filter.mpr ⟨mem_univ _,hvt⟩))

def bottomKey (L : SplitRows k) (v : Slot k) : ℕ :=
  if v ∈ bottomSet L then k + v.val else v.val

def bottomSorted (L : SplitRows k) (e : Equiv.Perm (Slot k)) :=
  ∀ i j, e i < e j ↔ bottomKey L i < bottomKey L j

theorem bottom_sort (L : SplitRows k) : ∃ e, bottomSorted L e := by
  let f i := univ.filter fun j => bottomKey L j < bottomKey L i
  have lt (i) : #(f i) < k-1 := by
    rw [← card_fin (k-1)]
    apply card_lt_card
    refine ⟨subset_univ _,fun h => ?_⟩
    exact (lt_irrefl _) (mem_filter.mp (h (mem_univ i))).2
  let g (i) : Slot k := ⟨_,lt i⟩
  have hlt (i j) (h : bottomKey L i < bottomKey L j) : g i < g j := by
    apply Fin.mk_lt_mk.mpr
    apply card_lt_card
    refine ⟨fun t ht => mem_filter.mpr ⟨mem_univ _,lt_trans (mem_filter.mp ht).2 h⟩,?_⟩
    intro h'
    exact (lt_irrefl _) (mem_filter.mp (h' (show i ∈ f j from mem_filter.mpr ⟨mem_univ _,h⟩))).2
  have hi : Function.Injective g := by
    intro i j hij
    rcases lt_trichotomy (bottomKey L i) (bottomKey L j) with h|h|h
    · exact ((hlt i j h).ne hij).elim
    · unfold bottomKey at h
      apply Fin.ext
      split at h <;> split at h <;> omega
    exact ((hlt j i h).ne hij.symm).elim
  refine ⟨Equiv.ofBijective g (Finite.injective_iff_bijective.mp hi),fun i j => ⟨?_,hlt i j⟩⟩
  change g i < g j → _
  intro h
  rcases lt_trichotomy (bottomKey L i) (bottomKey L j) with t|t|t
  · exact t
  · have e : f i = f j := by simp [f,t]
    exact (ne_of_lt h (by simp [g,e])).elim
  exact (hlt j i t).not_ge h.le |>.elim

def bottomRows (L : SplitRows k) (e : Equiv.Perm (Slot k)) : SplitRows k where
  left i := L.left (e.symm i)
  right i := L.right (e.symm i)
  bit u i := L.bit u (e.symm i)
  distinct := by
    intro u v h
    apply L.distinct
    funext i
    simpa using congrFun h (e i)
  first i := L.first _
  second i := L.second _
  off i j h := L.off _ _ (e.symm.injective.ne h)
  connected f h := L.connected f (fun i => by simpa using h (e i))

variable {e : Equiv.Perm (Slot k)}

theorem bottomSorted.ancestor (he : bottomSorted L e)
    (h : splitAncestor L v w) : splitAncestor (bottomRows L e) (e v) (e w) := by
  have hn := ancestor_not_bottom h
  constructor
  · apply (he v w).mpr
    simp only [bottomKey,hn,↓reduceIte]
    have : v.val < w.val := h.1
    split <;> omega
  intro j hj
  obtain ⟨t,rfl⟩ := e.surjective j
  have he' := (he t v).mp hj
  simp only [bottomKey,hn,↓reduceIte] at he'
  have htv : t < v := by split at he' <;> omega
  simpa [bottomRows] using h.2 t htv

theorem bottomSorted.canonical (he : bottomSorted L e) (hc : canonicalRows L) :
    canonicalRows (bottomRows L e) := by
  intro i u hi j hj
  obtain ⟨v,rfl⟩ := e.surjective i
  obtain ⟨w,rfl⟩ := e.surjective j
  simp only [bottomRows,Equiv.symm_apply_apply] at hi ⊢
  rcases lt_trichotomy w v with h|h|h
  · exact hc v _ hi w h
  · exact (hj.ne (congrArg e h)).elim
  rw [hc.later_false h]
  apply Bool.eq_false_iff.mpr
  intro ht
  have hl := (hc w _ ht v h).symm.trans hi
  have hn := ancestor_not_bottom (hc.left_true hl)
  have he' := (he w v).mp hj
  simp only [bottomKey,hn,↓reduceIte] at he'
  have hh : v.val < w.val := h
  split at he' <;> omega

theorem bottomSorted.prefix (he : bottomSorted L e) (hk : 2 ≤ k) (i : Fin k) :
    ∃ j : Fin k, ∀ v, (e v).val < j.val ↔ v ∈ initialSplits i \ bottomSet L := by
  let A := initialSplits i \ bottomSet L
  have hc : #A ≤ k-1 := (card_le_univ _).trans_eq (Fintype.card_fin _)
  refine ⟨⟨#A,by omega⟩,fun v => ?_⟩
  have hd (u t) (h : e t < e u) (hu : u ∈ A) : t ∈ A := by
    obtain ⟨hu,hn⟩ := mem_sdiff.mp hu
    have h' := (he _ _).mp h
    simp only [bottomKey,hn,↓reduceIte] at h'
    have hi : u.val < i.val := (mem_filter.mp hu).2
    split at h'
    · omega
    exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,by omega⟩,by assumption⟩
  constructor
  · intro hv
    by_contra h
    have ht : A.image e ⊆ Iio (e v) := by
      intro x hx
      obtain ⟨t,ht,rfl⟩ := mem_image.mp hx
      rw [mem_Iio]
      rcases lt_trichotomy (e t) (e v) with h'|h'|h'
      · exact h'
      · exact (h (e.injective h' ▸ ht)).elim
      exact (h (hd t v h' ht)).elim
    have h' := card_le_card ht
    rw [card_image_of_injective _ e.injective, Fin.card_Iio] at h'
    exact hv.not_ge h'
  intro hv
  have ht : Iio (e v) ⊂ A.image e := by
    constructor
    · intro x hx
      obtain ⟨t,rfl⟩ := e.surjective x
      exact mem_image_of_mem e (hd v t (mem_Iio.mp hx) hv)
    intro h
    exact (lt_irrefl _) (mem_Iio.mp (h (mem_image_of_mem e hv)))
  have h' := card_lt_card ht
  rwa [card_image_of_injective _ e.injective,Fin.card_Iio] at h'

end
end Rigidity
