import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.Convex.Topology
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Analysis.Convex.StdSimplex

namespace Rigidity
open Finset

def probVectors (ι : Type) [Fintype ι] : Set (ι → ℝ) :=
  {w | (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1}

theorem probVectors_compact (ι : Type) [Fintype ι] : IsCompact (probVectors ι) := by
  classical
  apply (isCompact_Icc (a := (0 : ι → ℝ)) (b := 1)).of_isClosed_subset
  · exact (isClosed_le continuous_const continuous_id).inter
      (isClosed_eq (by fun_prop) continuous_const)
  intro w hw
  exact ⟨hw.1,fun i =>
    (single_le_sum (f := w) (fun j _ => hw.1 j) (mem_univ i)).trans_eq hw.2⟩

theorem compact_hull {ι : Type} [Fintype ι] {K : Set (ι → ℝ)} (hK : IsCompact K) :
    IsCompact (convexHull ℝ K) := by
  classical
  let source (n : ℕ) := (probVectors (Fin n)) ×ˢ
    (Set.univ.pi (fun _ : Fin n => K))
  let avg (n : ℕ) (a : (Fin n → ℝ) × (Fin n → ι → ℝ)) := ∑ i, a.1 i • a.2 i
  have he : convexHull ℝ K = ⋃ n ∈ Set.Iic (Fintype.card ι + 1), avg n '' source n := by
    ext x
    rw [Set.mem_iUnion₂]
    constructor
    · intro hx
      obtain ⟨J,hJ,z,w,hz,hi,hw,hs,he⟩ := eq_pos_convex_span_of_mem_convexHull hx
      let e := (Fintype.equivFin J).symm
      have hle := hi.card_le_finrank_succ.trans
        (Nat.add_le_add_right (Submodule.finrank_le _) 1)
      rw [Module.finrank_pi] at hle
      refine ⟨Fintype.card J,hle,⟨w ∘ e,z ∘ e⟩,⟨⟨fun i => (hw _).le,?_⟩,
        fun i _ => hz ⟨e i,rfl⟩⟩,?_⟩
      · exact (e.sum_comp w).trans hs
      · exact (e.sum_comp (fun j => w j • z j)).trans he
    · rintro ⟨n,_,⟨w,z⟩,⟨⟨hw,hs⟩,hz⟩,rfl⟩
      exact (convex_convexHull ℝ K).sum_mem (fun i _ => hw i) hs
        (fun i _ => subset_convexHull ℝ K (hz i trivial))
  rw [he]
  refine (Set.finite_Iic _).isCompact_biUnion fun n _ =>
    ((probVectors_compact (Fin n)).prod (isCompact_univ_pi (fun _ => hK))).image ?_
  unfold avg
  fun_prop

end Rigidity
