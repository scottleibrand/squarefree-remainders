import Rigidity.ConvSymmetry

/-! On a nonconstant child the flip is a symmetry of all suffixes.
On a constant child it fixes the history strictly after the parent. -/
namespace Rigidity
open Finset
open scoped Classical
noncomputable section
variable {k : ℕ} {L : SplitRows k} {i : Fin k} {v j : Slot k}
  {d : Bool} {x y : BitColumn k} {τ : Equiv.Perm (Slot k)}

def onSide (L : SplitRows k) (v : Slot k) (d : Bool) (z : Fin k) :=
  inBlock L v z ∧ L.bit z v = d

def sideEdge (L : SplitRows k) (v : Slot k) (d : Bool) (j : Slot k) :=
  splitAncestor L v j ∧ L.bit (L.left j) v = d

def sideMixed (L : SplitRows k) (v : Slot k) (d : Bool) (x : BitColumn k) :=
  ∃ j, sideEdge L v d j ∧ splitLetter L j x ≠ 0

def flipSide (L : SplitRows k) (v : Slot k) (d : Bool) (x : BitColumn k) : BitColumn k :=
  fun z => if onSide L v d z then !(x z) else x z

def mirrorSide (L : SplitRows k) (v : Slot k) (d : Bool) (x : BitColumn k) : BitColumn k :=
  if sideMixed L v d x then flipSide L v d x else x

theorem side_left : onSide L v d (L.left v) ↔ false = d :=
  ⟨fun h => (L.first v).symm.trans h.2,fun h => ⟨block_left _ _,(L.first v).trans h⟩⟩

theorem side_right : onSide L v d (L.right v) ↔ true = d :=
  ⟨fun h => (L.second v).symm.trans h.2,fun h =>
    ⟨(block_edge (le_refl _)).mp (block_left _ _),(L.second v).trans h⟩⟩

theorem sideEdge.inside (he : sideEdge L v d j) :
    onSide L v d (L.left j) ∧ onSide L v d (L.right j) := by
  have hl : inBlock L v (L.left j) := fun a ha => (he.1.2 a ha).symm
  exact ⟨⟨hl,he.2⟩,⟨(block_edge he.1.1.le).mp hl,(L.off _ _ he.1.1.ne).symm.trans he.2⟩⟩

theorem side_const (hc : canonicalRows L) {a b : Fin k}
    (ha : onSide L v d a) (hb : onSide L v d b)
    (h : ∀ j, sideEdge L v d j → splitLetter L j x = splitLetter L j y) :
    liftBits x a - liftBits y a = liftBits x b - liftBits y b := by
  let z := liftBits x - liftBits y
  obtain ⟨c,e⟩ := Submodule.mem_span_singleton.mp (rowMap_remainder L z)
  have t := (congrFun e a).symm.trans (congrFun e b)
  simp only [Pi.sub_apply,Finset.sum_apply,Pi.smul_apply] at t
  have he (j : Slot k) (hj : ¬ sideEdge L v d j) : L.bit a j = L.bit b j := by
    rcases lt_trichotomy j v with hh|hh|hh
    · exact (ha.1 j hh).trans (hb.1 j hh).symm
    · subst j; exact ha.2.trans hb.2.symm
    have u {w} (hw : onSide L v d w) : L.bit w j = false := by
      by_contra! hh'
      have eh : L.bit w j = true := by simpa using hh'
      exact hj ⟨⟨hh,fun i hi => (hw.1 i hi).symm.trans (hc j w eh i (hi.trans hh))⟩,
        (hc j w eh _ hh).symm.trans hw.2⟩
    rw [u ha,u hb]
  have hsum : (∑ j : Slot k, rowMap L z j.val • rowIndicator L j a) =
      ∑ j : Slot k, rowMap L z j.val • rowIndicator L j b := by
    refine sum_congr rfl fun j _ => ?_
    by_cases hj : sideEdge L v d j
    · have hz : rowMap L z j.val = 0 := by
        unfold z
        rw [map_sub,Pi.sub_apply,rowMap_apply,rowMap_apply]
        exact sub_eq_zero.mpr (h j hj)
      simp [hz]
    simp [rowIndicator,liftBits,he j hj]
  rw [hsum] at t
  exact sub_left_inj.mp t

theorem side_bits (hc : canonicalRows L)
    (h : ∀ j, sideEdge L v d j → splitLetter L j x = splitLetter L j y)
    (hm : sideMixed L v d x) {z} (hz : onSide L v d z) : x z = y z := by
  obtain ⟨j,hj,ne⟩ := hm
  have ea := side_const hc hj.inside.1 hj.inside.2 h
  have eb := side_const hc hj.inside.1 hz h
  simp only [splitLetter,liftBits] at ea eb ne
  have eq : (if x (L.left j) then (1:ℚ) else 0) - (if y (L.left j) then 1 else 0) = 0 := by
    split_ifs at ea ne ⊢ <;> norm_num at *
  rw [eq] at eb
  split_ifs at eb <;> norm_num at * <;> grind


theorem flipSide_twice (L : SplitRows k) (v : Slot k) (d : Bool) :
    Function.Involutive (flipSide L v d) := by
  intro x
  ext z
  by_cases h : onSide L v d z <;> simp [flipSide,h]

theorem flipSide_sign (d : Bool) (x : BitColumn k) (hj : j ≠ v) (ha : ¬ splitAncestor L j v) :
    splitLetter L j (flipSide L v d x) =
      if sideEdge L v d j then -splitLetter L j x else splitLetter L j x := by
  by_cases hs : sideEdge L v d j
  · simp only [splitLetter,flipSide,liftBits,hs.inside.1,hs.inside.2,hs,↓reduceIte]
    cases x (L.right j) <;> cases x (L.left j) <;> norm_num
  have h : ¬ (onSide L v d (L.left j) ∨ onSide L v d (L.right j)) := by
    intro hh
    rcases lt_or_gt_of_ne hj with hlt|hlt
    · exact ha (block_above hlt (hh.imp And.left And.left))
    have hl : onSide L v d (L.left j) := by
      rcases hh with e|e
      · exact e
      exact ⟨(block_edge hlt.le).mpr e.1,(L.off _ _ hlt.ne).trans e.2⟩
    exact hs ⟨⟨hlt,fun z hz => (hl.1 z hz).symm⟩,hl.2⟩
  simp [splitLetter,liftBits,flipSide,(not_or.mp h).1,(not_or.mp h).2,hs]

theorem flipSide_mixed (x : BitColumn k) :
    sideMixed L v d (flipSide L v d x) ↔ sideMixed L v d x := by
  have he (j) (h : sideEdge L v d j) :
      splitLetter L j (flipSide L v d x) = -splitLetter L j x := by
    rw [flipSide_sign d x h.1.1.ne' (fun ha => h.1.1.not_gt ha.1),ite_eq_left h]
  constructor
  · rintro ⟨j,hj,hn⟩
    exact ⟨j,hj,by simpa [he _ hj] using hn⟩
  rintro ⟨j,hj,hn⟩
  exact ⟨j,hj,by simpa [he _ hj] using hn⟩

theorem mirrorSide_twice (L : SplitRows k) (v : Slot k) (d : Bool) :
    Function.Involutive (mirrorSide L v d) := by
  intro x
  by_cases h : sideMixed L v d x
  · simp [mirrorSide,h,flipSide_mixed,flipSide_twice _ _ _ x]
  simp [mirrorSide,h]

theorem flipSide_support (hv : v ∈ initialSplits i) (d : Bool)
    (hx : supportedBits L (initialSplits i) x) :
    supportedBits L (initialSplits i) (flipSide L v d x) := by
  intro j hj
  have hne : j ≠ v := fun e => hj (e.symm ▸ hv)
  have ha : ¬ splitAncestor L j v := fun h => hj
    (mem_filter.mpr ⟨mem_univ _,lt_trans (show j.val < v.val from h.1) (mem_filter.mp hv).2⟩)
  simp [flipSide_sign d x hne ha,hx j hj]

theorem mirrorSide_support (hv : v ∈ initialSplits i) (d : Bool)
    (hx : supportedBits L (initialSplits i) x) :
    supportedBits L (initialSplits i) (mirrorSide L v d x) := by
  unfold mirrorSide
  split
  · exact flipSide_support hv d hx
  exact hx

theorem mirrorSide_later (L : SplitRows k) (v : Slot k) (d : Bool) (x : BitColumn k)
    (ho : ∀ j u, splitAncestor L j u → τ j < τ u) :
    tailObservation L τ ((τ v).val + 1) (mirrorSide L v d x) (flipSide L v d x) := by
  intro j hj
  have hlt : τ v < τ j := hj
  unfold mirrorSide
  split
  · rfl
  rename_i hn
  rw [flipSide_sign d x (τ.injective.ne_iff.mp hlt.ne') (fun h => hlt.not_gt (ho _ _ h))]
  split
  · rename_i h
    have hz : splitLetter L j x = 0 := by by_contra e; exact hn ⟨_,h,e⟩
    simp [hz]
  rfl


theorem tail_side {n : ℕ} (ho : ∀ j u, splitAncestor L j u → τ j < τ u)
    (hn : n ≤ (τ v).val) (h : tailObservation L τ n x y) (j : Slot k)
    (hj : sideEdge L v d j) : splitLetter L j x = splitLetter L j y :=
  h _ (hn.trans (ho _ _ hj.1).le)

private theorem flipSide_add {z}
    (h : onSide L v d z → x z = y z) :
    liftBits (flipSide L v d x) z - liftBits (flipSide L v d y) z =
      liftBits x z - liftBits y z := by
  by_cases hz : onSide L v d z
  · simp [liftBits,flipSide,hz,h hz]
  simp [liftBits,flipSide,hz]

theorem flipSide_tail {n : ℕ} (ho : ∀ j u, splitAncestor L j u → τ j < τ u)
    (h : tailObservation L τ n x y)
    (he : n ≤ (τ v).val → ∀ z, onSide L v d z → x z = y z) :
    tailObservation L τ n (flipSide L v d x) (flipSide L v d y) := by
  intro j hj
  by_cases hn : n ≤ (τ v).val
  · have e := h j hj
    unfold splitLetter at *
    linarith [flipSide_add (he hn (L.left j)),flipSide_add (he hn (L.right j))]
  have hne : j ≠ v := by rintro rfl; contradiction
  have ha : ¬ splitAncestor L j v := fun ha => hn (hj.trans (ho _ _ ha).le)
  rw [flipSide_sign d x hne ha,flipSide_sign d y hne ha,h j hj]

private theorem mirrorSide_tail (hc : canonicalRows L) (d : Bool)
    (ho : ∀ j u, splitAncestor L j u → τ j < τ u)
    {n : ℕ} (h : tailObservation L τ n x y) :
    tailObservation L τ n (mirrorSide L v d x) (mirrorSide L v d y) := by
  by_cases hn : n ≤ (τ v).val
  · have he := tail_side (d := d) ho hn h
    have hm : sideMixed L v d x ↔ sideMixed L v d y := by
      constructor
      · rintro ⟨j,hj,hx⟩
        exact ⟨j,hj,(he _ hj) ▸ hx⟩
      rintro ⟨j,hj,hy⟩
      exact ⟨j,hj,(he _ hj).symm ▸ hy⟩
    unfold mirrorSide
    rw [← hm]
    by_cases hx : sideMixed L v d x
    · rw [ite_eq_left hx,ite_eq_left hx]
      exact flipSide_tail ho h (fun _ _ hz => side_bits hc he hx hz)
    rw [ite_eq_right hx,ite_eq_right hx]
    exact h
  have hf := flipSide_tail (v := v) (d := d) ho h (fun hn' => (hn hn').elim)
  intro j hj
  have hl := Nat.le_trans (Nat.lt_of_not_ge hn) hj
  rw [mirrorSide_later _ _ _ x ho j hl,mirrorSide_later _ _ _ y ho j hl]
  exact hf j hj

theorem mirrorSide_iff (hc : canonicalRows L) (v : Slot k) (d : Bool)
    (ho : ∀ j u, splitAncestor L j u → τ j < τ u)
    (n : ℕ) (x y : BitColumn k) :
    tailObservation L τ n (mirrorSide L v d x) (mirrorSide L v d y) ↔ tailObservation L τ n x y := by
  refine ⟨fun h => ?_,mirrorSide_tail hc d ho⟩
  simpa only [mirrorSide_twice L v d x,mirrorSide_twice L v d y] using mirrorSide_tail (v := v) hc d ho h

end
end Rigidity
