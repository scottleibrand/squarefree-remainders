import Rigidity.MemoryMarginal
import Rigidity.SharpPrices

/-! Relative surplus at a vertex, via a single Bellman step.
Retaining the strict ancestors costs no more than the advantage
of a single free root. -/
namespace Rigidity
open Finset Real Filter
open scoped Classical Topology
noncomputable section

variable {k n : ℕ}
variable {L : SplitRows k} {p q c d : Prices k} {A B D T : SplitSet k}
  {τ σ : Equiv.Perm (Slot k)} {u v w i : Slot k}

variable {x : BitColumn k} {μ : BitColumn k → ℝ}

theorem memory_stem_ideal (L : SplitRows k) (u : Slot k) :
    lowerIdeal L (memoryStem L u) := by
  intro i j e hj
  apply memoryStem_mem.mpr
  right
  rcases memoryStem_mem.mp hj with rfl|hj
  · exact e
  exact (e.trans_child hj).1

theorem memory_ancestor_gain (h : SharpSeries L 1 p) (hk : 2 ≤ k) (hc : canonicalRows L)
    (hb : lowerIdeal L B) (hs : memoryStem L u ⊆ B)
    (ht : ∀ j ∈ B, j ∉ memoryStem L u → splitAncestor L u j) :
    lowerSurplus L (memoryStem L u) p ≤ lowerSurplus L B p := by
  induction B using Finset.strongInductionOn with
  | _ B ih =>
    by_cases he : B ⊆ memoryStem L u
    · rw [Subset.antisymm he hs]
    obtain ⟨j,hj,hj'⟩ := not_subset.mp he
    have hne : B.Nonempty := ⟨_,hj⟩
    obtain ⟨v,hv,hm⟩ := B.exists_max_image id hne
    have hv' : v ∉ memoryStem L u := fun e => (ht _ hj hj').1.not_ge
      ((hm _ hj).trans ((memoryStem_mem.mp e).elim (fun h => h.le) (fun h => h.1.le)))
    have hmax (i) (hi : i ∈ B.erase v) : i < v :=
      lt_of_le_of_ne (hm _ (mem_of_mem_erase hi)) (mem_erase.mp hi).1
    have hb' : lowerIdeal L (B.erase v) := by
      intro i l e hl
      exact mem_erase.mpr ⟨(e.1.trans (hmax _ hl)).ne,hb _ _ e (mem_of_mem_erase hl)⟩
    have hs' : memoryStem L u ⊆ B.erase v :=
      fun i hi => mem_erase.mpr ⟨fun e => hv' (e ▸ hi),hs hi⟩
    apply (ih _ (erase_ssubset hv) hb' hs' (fun j hj => ht j (mem_of_mem_erase hj))).trans
    have h₀ : v.val ≠ 0 := Nat.ne_of_gt (Nat.zero_lt_of_lt (ht _ hv hv').1)
    have h₁ := sharpMarginal hk hc h.cone hb'
      (lowerPrefix_ideal h.chronology v.val)
      (fun i hi => lowerPrefix_mem.mpr (hmax _ hi)) (by simp)
      (v:=v) (by rwa [insert_erase hv])
    have h₂ := h.stage (v.val+1) v.isLt
    have h₃ := h.stage v.val v.isLt.le
    rw [lowerPrefix_succ,show (1:Equiv.Perm (Slot k)).symm v = v from rfl,
      ite_eq_right (Nat.succ_ne_zero _)] at h₂
    rw [ite_eq_right h₀] at h₃
    rw [insert_erase hv,h₂,h₃] at h₁
    linarith

theorem SharpTrack.active (h : SharpTrack L p τ A T c)
    (ha : lowerIdeal L A) (hi : i ∉ A) : c i = 0 := by
  induction h with
  | start => rfl
  | skip _ _ ih => exact ih
  | @step u _ _ _ hu _ _ _ ih =>
    have he : i ∉ exchAnc L u := fun e => hi (ha _ _ (exchAnc_mem.mp e) hu)
    have he' : i ≠ u := fun e => hi (e.symm ▸ hu)
    simp only [exchUpdate,exchRun,exchNext,he,he',↓reduceIte,ih]

theorem memory_stem_overlap {j : Slot k} (hs : B ⊆ memoryTree L u)
    (hj : j ∈ B.erase u) : splitAncestor L u j :=
  (memoryTree_mem.mp (hs (mem_of_mem_erase hj))).resolve_left (mem_erase.mp hj).1

end
end Rigidity
