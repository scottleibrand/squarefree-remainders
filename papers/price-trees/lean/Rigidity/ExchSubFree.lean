import Rigidity.ExchSubSquare

/-! The bit pattern only enters the price update through indicators that
all remaining differences on a subtree vanish. -/
namespace Rigidity
open Finset Real
open scoped Classical
noncomputable section
variable {k : ℕ} {L : SplitRows k} {p : Prices k} {A B : SplitSet k}
  {τ : Equiv.Perm (Slot k)} {μ : BitColumn k → ℝ} {v w : Slot k}
variable {c d e f : Prices k} {P Q U : SplitSet k} {a b t i j : ℕ} {r s l : ℝ}
variable {u : Slot k} {x y : BitColumn k}

structure exchSubStage (L : SplitRows k) (A B : SplitSet k) (v : Slot k) : Prop where
  ideal : lowerIdeal L A
  sub : B ⊆ A
  mem : v ∈ B
  prior : ∀ i, splitAncestor L i v → i ∉ B
  later : ∀ i ∈ A, splitAncestor L v i → i ∈ B

theorem exchSubStage.old (h : exchSubStage L A B v) (g : splitAncestor L u v) :
    u ∈ A \ B := mem_sdiff.mpr ⟨h.ideal _ _ g (h.sub h.mem),h.prior _ g⟩

theorem exchSubStage.erase (h : exchSubStage L A B v) :
    A \ B.erase v = insert v (A \ B) := by
  ext i
  simp only [mem_sdiff,mem_erase,mem_insert]
  have := h.sub h.mem
  grind

theorem exchSubStage.not_old (h : exchSubStage L A B v) : v ∉ A \ B :=
  fun g => (mem_sdiff.mp g).2 h.mem

theorem exchBoth_iff :
    exchBoth L B v x ↔ ∀ u ∈ B, splitAncestor L v u → splitLetter L u x = 0 := by
  refine ⟨fun h u hu he => ?_,fun h => ⟨fun i hi hg _ => h i hi hg,fun i hi hg _ => h i hi hg⟩⟩
  cases e : L.bit (L.left u) v
  · exact h.1 _ hu he e
  · exact h.2 _ hu he e

theorem exchBoth_down (h : exchBoth L B v x) (hu : splitAncestor L v u) :
    exchBoth L B u x :=
  exchBoth_iff.mpr fun _ hi g => exchBoth_iff.mp h _ hi (hu.trans_child g).1

theorem exchBoth_erase (h : ¬ splitAncestor L u v) :
    exchBoth L B u x ↔ exchBoth L (B.erase v) u x := by
  rw [exchBoth_iff,exchBoth_iff]
  exact ⟨fun g i hi => g _ (mem_of_mem_erase hi),
    fun g i hi hg => g i (mem_erase.mpr ⟨fun e => h (e ▸ hg),hi⟩) hg⟩

theorem exchBoth_mark (hv : v ∈ B) (h : splitAncestor L u v) :
    exchBoth L B u x ↔ exchBoth L (B.erase v) u x ∧ exchMerge L B v x := by
  constructor
  · intro g
    exact ⟨exchBoth_iff.mpr (fun _ hi => exchBoth_iff.mp g _ (mem_of_mem_erase hi)),
      exchBoth_down g h,exchBoth_iff.mp g _ hv h⟩
  rintro ⟨g,_,g'⟩
  apply exchBoth_iff.mpr
  intro i hi hg
  by_cases he : i = v
  · exact he.symm ▸ g'
  exact exchBoth_iff.mp g _ (mem_erase.mpr ⟨he,hi⟩) hg

theorem exchMerge_direct (hc : canonicalRows L) (hu : directSplit L v u) (hm : u ∈ B) :
    exchMerge L B u x ↔ childFree L B v (L.bit (L.left u) v) x := by
  constructor
  · rintro ⟨g,h⟩ i hi hg he
    by_cases e : i = u
    · exact e.symm ▸ h
    exact exchBoth_iff.mp g _ hi (hu.same_side hc hg he e)
  intro h
  refine ⟨exchBoth_iff.mpr (fun i hi hg => ?_),h _ hm hu.1 rfl⟩
  obtain ⟨g,e⟩ := hu.1.trans_child hg
  exact h _ hi g e

theorem exchSubStage.merge (h : exchSubStage L A B v) (hu : u ∈ B.erase v) :
    exchMerge L B u x ↔ exchMerge L (B.erase v) u x :=
  and_congr_left fun _ => exchBoth_erase (fun g => h.prior u g (mem_of_mem_erase hu))

theorem exchSubStage.direct (h : exchSubStage L A B v) {b : Bool} (hg : ¬ childFree L B v b x) :
    ∃ i ∈ B.erase v, directSplit L v i ∧ L.bit (L.left i) v = b := by
  let P := B.filter fun i => splitAncestor L v i ∧ L.bit (L.left i) v = b
  have ne : P.Nonempty := by
    by_contra hn
    exact hg fun i hi he hb => (hn ⟨_,mem_filter.mpr ⟨hi,he,hb⟩⟩).elim
  obtain ⟨i,hi,hmin⟩ := P.exists_min_image id ne
  obtain ⟨hi,he,hb⟩ := mem_filter.mp hi
  refine ⟨_,mem_erase.mpr ⟨he.1.ne',hi⟩,⟨he,?_⟩,hb⟩
  rintro ⟨j,hj,hj'⟩
  have hjb := (hj.trans_child hj').2.symm.trans hb
  have hjm := h.later j (h.ideal j i hj' (h.sub hi)) hj
  exact hj'.1.not_ge (hmin _ (mem_filter.mpr ⟨hjm,hj,hjb⟩))

theorem exchFree_congr (b : Bool)
    (g : pressLetters L (B.erase v) x y) :
    childFree L B v b x ↔ childFree L B v b y := by
  classical
  unfold childFree
  refine forall_congr' fun i => forall_congr' fun hi => forall_congr' fun he => ?_
  rw [g i (mem_erase.mpr ⟨he.1.ne',hi⟩)]

theorem exchBoth_congr (u : Slot k) (g : pressLetters L B x y) :
    exchBoth L B u x ↔ exchBoth L B u y := by
  simp only [exchBoth_iff]
  refine forall_congr' fun i => forall_congr' fun hi => ?_
  rw [g i hi]

end
end Rigidity
