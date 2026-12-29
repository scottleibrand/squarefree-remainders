import Rigidity.PriceGraft
import Rigidity.PriceScore
import Rigidity.MemoryRoot
import Rigidity.TernaryPressure
namespace Rigidity
open Finset Real Filter
open scoped Classical Topology
noncomputable section
variable {k m n : ℕ} {L : SplitRows k} {p q : Prices k} {W : Slot k → List Bool}
  {z d R : ℝ}
variable {M : SplitRows m} {V : Slot m → List Bool} {A : SplitSet m} {u : List Bool}
  {f : Slot m → Slot k} {i j : Slot m}

theorem price_single (hm : 2 ≤ m) (g : SpectralLabels M V) (x : PriceBox)
    (hz : i.val = 0) : log 3 - 1 ≤ lowerSurplus M {i} (fun j => priceAt x (V j)) := by
  let r (j : Slot m) := priceAt x (V j)
  let t := memoryScale r {i} 0
  let l : Fin m := ⟨m-1,by omega⟩
  have e : initialSplits l = univ := by
    ext j
    exact iff_of_true (mem_filter.mpr ⟨mem_univ _,j.isLt⟩) (mem_univ _)
  have hs := memory_scale_zero (p:=r) (fun j => priceAt_pos _ _) M univ {i}
  have ht : t i = 1 := by simp [t,memoryScale,r,price_zero g hz,priceAt]
  have ha : ∑ j, t j = 1 := by
    rw [sum_eq_single i]
    · exact ht
    · intro j _ hj; simp [t,memoryScale,hj]
    simp
  have hv := lowerPress_initial g.canonical l t
  rw [e] at hv
  rw [univ_inter] at hs
  change _ ≤ lowerSurplus M {i} r
  rw [←hs,lowerSurplus,hv,ha]
  have hh := splitPressure_slot M i t
  rw [ht,one_mul] at hh
  exact sub_le_sub hh le_rfl

theorem price_root_mem (g : SpectralLabels M V) (ha : lowerIdeal M A)
    (hn : A.Nonempty) (hz : i.val = 0) : i ∈ A := by
  obtain ⟨j,hj⟩ := hn
  by_cases he : i = j
  · rwa [he]
  exact ha _ _ ((g.ancestor _ _).mpr ⟨by simp [price_zero g hz],he⟩) hj

theorem price_prefix_repr (g : SpectralLabels M V) (ha : lowerIdeal M A) (hi : i ∈ A)
    {v : List Bool} (he : v <+: V i) : ∃ j ∈ A, V j = v := by
  obtain ⟨j,hj⟩ := g.closed i v he
  refine ⟨j,?_,hj⟩
  by_cases h : j = i
  · rwa [h]
  exact ha _ _ ((g.ancestor _ _).mpr ⟨hj.symm ▸ he,h⟩) hi


end
end Rigidity
