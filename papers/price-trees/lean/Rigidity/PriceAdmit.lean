import Rigidity.PriceImage

namespace Rigidity
open Finset Real Filter
open scoped Classical Topology
noncomputable section
variable {k m n : ℕ} {L : SplitRows k} {p q : Prices k} {W : Slot k → List Bool}
  {z d R : ℝ}
variable {M : SplitRows m} {V : Slot m → List Bool} {A : SplitSet m} {u : List Bool}
  {f : Slot m → Slot k} {i j : Slot m}

theorem priceGraft.admissible (hk : 2 ≤ k) (h : SpectralLabels L W)
    (hp : SharpSeries L 1 p) {x : PriceBox} (hg : priceGraft W p x) :
    priceAdmissible x := by
  intro u m hm M V g A ha hn
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    by_cases hin : ∀ i ∈ A, ∃ j, W j = u ++ V i
    · exact price_all_inside hk hm h g hp hg ha hn hin
    push Not at hin
    obtain ⟨j,hj,hmj⟩ := hin
    let D := A.filter fun i => ¬ ∃ t, W t = u ++ V i
    have hd : D.Nonempty := ⟨j,mem_filter.mpr ⟨hj,not_exists.mpr hmj⟩⟩
    obtain ⟨i,hi,hmax⟩ := D.exists_max_image id hd
    obtain ⟨hi,hout⟩ := mem_filter.mp hi
    have he : lowerIdeal M (A.erase i) := by
      intro r s hrs hs
      have hs' := mem_of_mem_erase hs
      refine mem_erase.mpr ⟨?_,ha _ _ hrs hs'⟩
      rintro rfl
      apply hrs.1.not_ge (hmax s (mem_filter.mpr ⟨hs',?_⟩))
      rintro ⟨t,ht⟩
      apply hout
      obtain ⟨v,hv⟩ := ((g.ancestor _ _).mp hrs).1
      exact h.closed t _ ⟨v,by rw [ht,List.append_assoc,hv]⟩
    by_cases hz : i.val = 0
    · have ht : A.erase i = ∅ := by
        by_contra ht
        exact notMem_erase _ _ (price_root_mem g he (nonempty_iff_ne_empty.mpr ht) hz)
      have he' := insert_erase hi
      rw [ht] at he'
      rw [←he']
      exact price_single hm g _ hz
    obtain ⟨j,hd⟩ := lowerOrder_parent (show 0 < i.val by omega) M
    have hn' : (A.erase i).Nonempty :=
      ⟨j,mem_erase.mpr ⟨hd.1.1.ne,ha _ _ hd.1 hi⟩⟩
    refine le_trans (ih _ (erase_ssubset hi) he hn') ?_
    have heq : priceAt (priceShift u x) (V i) =
        sharpU * priceAt (priceShift u x) (V j) := by
      rw [g.direct.mp hd,priceAt_child,priceShift,mul_comm]
      rw [hg.2]
      rw [g.direct.mp hd] at hout
      rwa [List.append_assoc]
    have h' := sharpU_insert hm g.canonical (priceAt_cone (priceShift u x) g)
      he (by rwa [insert_erase hi]) (notMem_erase i A) hd heq
    rwa [insert_erase hi] at h'

end
end Rigidity
