import Rigidity.PriceSpace
import Rigidity.SharpMovePlace
import Rigidity.LowerOrderExtend

namespace Rigidity
open Finset Real Filter
open scoped Classical Topology
noncomputable section
variable {k m n : ℕ} {L : SplitRows k} {p q : Prices k} {W : Slot k → List Bool}
  {z d R : ℝ}
variable {M : SplitRows m} {V : Slot m → List Bool} {A : SplitSet m} {u : List Bool}
  {f : Slot m → Slot k} {i j : Slot m}

theorem price_direct (h : SpectralLabels L W) (a b : Slot k) (c : Bool)
    (e : W b = W a ++ [c]) :
    directSplit L a b ∧ L.bit (L.left b) a = c := by
  have g : L.bit (L.left b) a = c := by
    cases c
    · apply Bool.eq_false_iff.mpr
      rw [Ne,h.right,e]
      simp
    exact (h.right _ _).mpr (by rw [e])
  exact ⟨h.direct.mpr (by rw [g,e]),g⟩

theorem price_zero (h : SpectralLabels M V) (hi : i.val = 0) : V i = [] := by
  obtain ⟨j,hj⟩ := h.closed i [] (by simp)
  by_contra hn
  have g := ((h.ancestor j i).mpr ⟨by simp [hj], fun e => hn (e ▸ hj)⟩).1
  exact (Nat.not_lt_zero _ (hi ▸ (show j.val < i.val from g)))

theorem price_left (hc : canonicalRows M) (hd : directSplit M i j) :
    M.left j = if M.bit (M.left j) i then M.right i else M.left i := by
  rcases sharpMove_left hc hd with h|h <;> simp [h,M.first,M.second]

theorem price_right_inj (hc : canonicalRows M) : Function.Injective M.right := by
  have d (a b : Slot m) (hab : a < b) : M.right a ≠ M.right b := by
    intro he
    have h := M.off a b hab.ne'
    rw [hc.later_false hab,he,M.second] at h
    contradiction
  intro a b he
  exact le_antisymm (le_of_not_gt fun h => d _ _ h he.symm) (le_of_not_gt fun h => d _ _ h he)

def priceCopy (M : SplitRows m) (L : SplitRows k) (f : Slot m → Slot k)
    (a : Slot k) (x : BitColumn k) : BitColumn m :=
  fun r => if h : ∃ i, M.right i = r then x (L.right (f h.choose)) else x (L.left a)

theorem priceCopy_right (hc : canonicalRows M) (x : BitColumn k) (a : Slot k) :
    priceCopy M L f a x (M.right i) = x (L.right (f i)) := by
  have he : ∃ j, M.right j = M.right i := ⟨i,rfl⟩
  simp only [priceCopy,dite_eq_left he,price_right_inj hc he.choose_spec]

theorem priceCopy_left (h : SpectralLabels L W) (g : SpectralLabels M V)
    (ha : lowerIdeal M A) (hf : ∀ j ∈ A, W (f j) = u ++ V j)
    {a : Slot k} (e : W a = u) (x : BitColumn k) (hi : i ∈ A) :
    priceCopy M L f a x (M.left i) = x (L.left (f i)) := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    by_cases hz : i.val = 0
    · have ht : f i = a := h.inj (by rw [hf i hi,price_zero g hz,List.append_nil,e])
      have hn : ¬ ∃ j, M.right j = M.left i := by
        rintro ⟨j,hj⟩
        have ho := M.second j
        rw [hj] at ho
        have := (g.canonical.left_true ho).1
        exact Nat.not_lt_zero j.val (hz ▸ (show j.val < i.val from this))
      rw [priceCopy,dite_eq_right hn,ht]
    obtain ⟨j,hd⟩ := lowerOrder_parent (show 0 < i.val by omega) M
    have hj := ha _ _ hd.1 hi
    obtain ⟨hd',hb⟩ := price_direct h (f j) (f i) (M.bit (M.left i) j)
      (by rw [hf i hi,hf j hj,g.direct.mp hd,List.append_assoc])
    rw [price_left g.canonical hd,price_left h.canonical hd',hb]
    split
    · exact priceCopy_right g.canonical x a
    exact ih j hd.1.1 hj


end
end Rigidity
