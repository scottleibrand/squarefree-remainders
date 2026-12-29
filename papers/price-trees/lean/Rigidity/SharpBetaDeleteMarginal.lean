import Rigidity.SharpBetaDeleteSeries
import Rigidity.ExchSub
import Rigidity.LowerOrderSwap
namespace Rigidity
open Finset Real
open scoped Classical
noncomputable section
variable {k : ℕ} {L : SplitRows k} {p q b g : Prices k} {A B : SplitSet k}
  {τ : Equiv.Perm (Slot k)} {v w : Slot k} {n : ℕ}

/-- Marginal gains can only decrease when more splits are present.
All intermediate sets stay closed under ancestors. -/
theorem sharpMarginal (hk : 2 ≤ k) (hc : canonicalRows L) (hp : lowerCone L p)
    (ha : lowerIdeal L A) (hb : lowerIdeal L B) (hs : A ⊆ B)
    (hv : v ∉ B) (hu : lowerIdeal L (insert v A)) :
    lowerSurplus L (insert v B) p - lowerSurplus L B p ≤
      lowerSurplus L (insert v A) p - lowerSurplus L A p := by
  induction B using Finset.strongInductionOn with
  | _ B ih =>
    by_cases he : B ⊆ A
    · rw [Subset.antisymm he hs]
    obtain ⟨u,hB,hA⟩ := not_subset.mp he
    have hex : (B \ A).Nonempty := ⟨u,mem_sdiff.mpr ⟨hB,hA⟩⟩
    obtain ⟨w,hw,hm⟩ := (B \ A).exists_max_image id hex
    obtain ⟨hw,hw'⟩ := mem_sdiff.mp hw
    have hf : A ⊆ B.erase w :=
      fun i hi => mem_erase.mpr ⟨fun e => hw' (e ▸ hi),hs hi⟩
    have hg : lowerIdeal L (B.erase w) := by
      intro i j h hj
      have hj' := mem_of_mem_erase hj
      refine mem_erase.mpr ⟨?_,hb _ _ h hj'⟩
      rintro rfl
      exact h.1.not_ge (hm _ (mem_sdiff.mpr ⟨hj',fun e => hw' (ha _ _ h e)⟩))
    have hg' : lowerIdeal L (insert v (B.erase w)) := by
      intro i j h hj
      rcases mem_insert.mp hj with rfl|hj
      · exact insert_subset_insert _ hf (hu _ _ h (mem_insert_self ..))
      exact mem_insert_of_mem (hg _ _ h hj)
    have hn : v ∉ B.erase w := fun h => hv (mem_of_mem_erase h)
    have hw₀ := ih _ (erase_ssubset hw) hg hf hn
    have hd := lowerSurplus_submod lowerSubmod_proof hk hc hp hg
      (show w ≠ v from fun e => hv (e ▸ hw)) (by simp) hn
      (by rwa [insert_erase hw]) hg'
    rw [insert_erase hw] at hd
    linarith

theorem sharpInter (ha : lowerIdeal L A) (hb : lowerIdeal L B) :
    lowerIdeal L (A ∩ B) := by
  intro i j h hj
  exact mem_inter.mpr ⟨ha i j h (mem_inter.mp hj).1,hb i j h (mem_inter.mp hj).2⟩

theorem sharpRoot_common (ha : lowerIdeal L A) (h : A.Nonempty)
    (hv : lowerIdeal L {v}) : v ∈ A := by
  have he : v.val = 0 := by
    by_contra! ht
    obtain ⟨i,hi⟩ := lowerOrder_parent (Nat.pos_of_ne_zero ht) L
    exact hi.1.1.ne (mem_singleton.mp (hv _ _ hi.1 (mem_singleton_self _)))
  obtain ⟨u,hu⟩ := h
  by_cases hg : v = u
  · exact hg.symm ▸ hu
  exact ha _ _ ⟨lt_of_le_of_ne (show v ≤ u by exact show v.val ≤ u.val by omega) hg,
    fun j hj => False.elim (by have : j.val < v.val := hj; omega)⟩ hu


end
end Rigidity
