import Rigidity.PairInputs
import Rigidity.CreditProof

namespace Rigidity
open Finset Filter
open scoped Classical Topology

/-- A right-subtree correction cancels precisely one row difference.
Freshness ensures that two corrected sets cannot become identical. -/
theorem equalSums_of_pairs {k : ℕ} (hk : 2 ≤ k) {L : SplitRows k} {B R : Finset ℕ}
    (hd : Disjoint B R) (h : balances L B R) : equalSums k (B ∪ R) := by
  obtain ⟨U,z,hu,hz,rfl,he⟩ := h
  let pick (u : Fin k) (i : Fin (k-1)) := z (i,L.bit u i)
  let V (u : Fin k) := univ.image (pick u)
  let C (u : Fin k) := U u ∪ V u
  have hv (u : Fin k) : V u ⊆ univ.image z := by
    intro n hn
    obtain ⟨i,_,rfl⟩ := mem_image.mp hn
    exact mem_image_of_mem z (mem_univ _)
  have hinj : Function.Injective C := by
    intro u v huv
    apply L.distinct
    funext i
    have hm : pick u i ∈ C v := huv ▸ mem_union_right _ (mem_image_of_mem _ (mem_univ i))
    rcases mem_union.mp hm with hm|hm
    · exact False.elim ((disjoint_left.mp hd) (hu _ hm)
        (hv u (mem_image_of_mem _ (mem_univ i))))
    obtain ⟨j,_,hj⟩ := mem_image.mp hm
    have hp : (j,L.bit v j) = (i,L.bit u i) := hz hj
    obtain rfl := congrArg Prod.fst hp
    exact (congrArg Prod.snd hp).symm
  let f (u : Fin k) := ∑ n ∈ C u, n
  have hf (u : Fin k) : f u = (∑ n ∈ U u, n) + ∑ i, pick u i := by
    unfold f C V
    rw [sum_union (Disjoint.mono (hu u) (hv u) hd), sum_image]
    intro i _ j _ hij
    exact congrArg Prod.fst (hz hij)
  have same : ∀ i, f (L.left i) = f (L.right i) := by
    intro i
    rw [hf,hf, ← add_sum_erase _ _ (mem_univ i), ← add_sum_erase univ (pick (L.right i))
      (mem_univ i), ← add_assoc, ← add_assoc]
    congr 1
    · simpa [pick,L.first,L.second] using he i
    · exact sum_congr rfl (fun j hj => by simp [pick,L.off i j (mem_erase.mp hj).1])
  refine ⟨univ.image C, f ⟨0,by omega⟩, ?_, ?_⟩
  · simp [card_image_of_injective _ hinj]
  intro Y hy
  obtain ⟨u,_,rfl⟩ := mem_image.mp hy
  exact ⟨union_subset_union (hu u) (hv u),L.connected f same u _⟩

/-- The weak old predicate alone is equivalent to the limiting event.
It must not be counted as an independent probabilistic estimate. -/
theorem finiteRescue_iff {k : ℕ} {b : ℝ} :
    finiteRescue k b ↔ Tendsto (fun D : ℝ => logProb D (treeEvent k b D)) atTop (𝓝 1) := by
  refine ⟨rescue_tendsto,fun h δ hd => ⟨1,zero_lt_one,le_rfl,fun J => ?_⟩⟩
  filter_upwards [h.eventually (lt_mem_nhds (show 1-δ < 1 by linarith))] with D hD
  refine ⟨fun _ => ambient D,monotone_const,fun j _ => ⟨treeEvent k b D,?_,?_⟩⟩
  · rw [logProb_complement]
    linarith
  · rw [one_mul]
    apply logProb_mono
    intro A ha he
    exact ⟨he.1,fun hm => hm (by simpa [inter_eq_left.mpr ha] using he.2)⟩

end Rigidity
