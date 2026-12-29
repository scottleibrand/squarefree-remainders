import Rigidity.LowerOrderGibbs
import Rigidity.ExchSubInputs
namespace Rigidity
open Finset Filter
open scoped Classical Topology
noncomputable section
variable {k : ℕ} {L : SplitRows k} {p : Prices k} {A B : SplitSet k}
  {π : Equiv.Perm (Slot k)} {q : BitColumn k → ℝ} {v w : Slot k}

variable {i : Fin k} {x y : BitColumn k}

structure LowerFork (L : SplitRows k) (i : Fin k) (A B : SplitSet k) (v : Slot k) : Prop where
  canon : canonicalRows L
  legal : legalSplits L i A
  subset : B ⊆ A
  active : v ∈ B
  larger : ∀ u ∈ A, splitAncestor L v u → u ∈ B
  above : ∀ u ∈ B, ¬splitAncestor L u v

namespace LowerFork
variable (h : LowerFork L i A B v)
include h

theorem free (b : Bool) (x : BitColumn k) :
    pressFree L v b (retainedBits L A x) ↔ childFree L B v b x := by
  rw [pressFree_iff]
  constructor
  · intro e j hj he ht
    simpa [retainedBits_eq h.canon h.legal,h.subset hj] using
      e j ((pressChild_mem ..).mpr ⟨he,ht⟩)
  intro e j hj
  obtain ⟨he,ht⟩ := (pressChild_mem ..).mp hj
  rw [retainedBits_eq h.canon h.legal]
  split
  next ha => exact e j (h.larger j ha he) he ht
  rfl

theorem desc (he : pressLetters L (B.erase v) x y) :
    pressLetters L (pressDesc L v) (retainedBits L A x) (retainedBits L A y) := by
  intro j hj
  have hh := (pressDesc_iff ..).mp hj
  simp only [retainedBits_eq h.canon h.legal]
  split
  next ha => exact he j (mem_erase.mpr ⟨hh.1.ne',h.larger j ha hh⟩)
  rfl

theorem joint (x y : BitColumn k) :
    pressLetters L B x y ↔ pressLetters L (B.erase v) x y ∧
      pressCode L v (retainedBits L A x) = pressCode L v (retainedBits L A y) := by
  have ht : v ∈ A := h.subset h.active
  constructor
  · intro he
    have he' : pressLetters L (B.erase v) x y := fun j hj => he j (mem_of_mem_erase hj)
    refine ⟨he',pressCode_congr h.canon ?_⟩
    intro j hj
    rcases mem_insert.mp hj with e|e
    · subst j;simpa [retainedBits_eq h.canon h.legal,ht] using he v h.active
    exact h.desc he' j e
  rintro ⟨he,he'⟩ j hj
  by_cases hv : j = v
  · subst j
    simpa [retainedBits_eq h.canon h.legal,ht] using
      pressCode_eq v h.canon (h.desc he) he' v (mem_insert_self ..)
  exact he j (mem_erase.mpr ⟨hv,hj⟩)

theorem keep (x : BitColumn k) (a : Fin 3) :
    pressLetters L (B.erase v) x (forkLift L v (retainedBits L A x,a)) := by
  intro j hj
  obtain ⟨hne,hm⟩ := mem_erase.mp hj
  have hh : splitLetter L j x = splitLetter L j (retainedBits L A x) := by
    simp [retainedBits_eq h.canon h.legal,h.subset hm]
  rw [hh]
  rcases lt_or_gt_of_ne hne with he|he
  · have hl : ¬inBlock L v (L.left j) := fun e => h.above j hm (block_above he (.inl e))
    have hr : ¬inBlock L v (L.right j) := fun e => h.above j hm (block_above he (.inr e))
    simp [forkLift,splitLetter,liftBits,hl,hr]
  exact (forkLift_diff he).symm

theorem code {a : Fin 3} {z : ℝ} (hw : 0 < forkWeight L v z (retainedBits L A x) a) :
    pressCode L v (retainedBits L A (forkLift L v (retainedBits L A x,a))) = a := by
  refine Eq.trans (pressCode_congr h.canon ?_) (forkLift_code hw)
  intro j hj
  rw [retainedBits_eq h.canon h.legal]
  split
  next => rfl
  next ha =>
    rcases mem_insert.mp hj with e|he
    · exact (ha (e.symm ▸ h.subset h.active)).elim
    rw [forkLift_diff ((pressDesc_iff ..).mp he).1,retainedBits_eq h.canon h.legal,ite_eq_right ha]

end LowerFork

end
end Rigidity
