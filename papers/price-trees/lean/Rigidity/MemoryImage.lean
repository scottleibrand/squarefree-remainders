import Rigidity.SpectralRoot
import Rigidity.MemoryBound
import Rigidity.SharpBetaMinimum
import Rigidity.SharpPrices

/-! A one-sided row certificate for the true exponent. We only read
transitions along internal edges of finite exact-price trees.
This avoids assuming balanced limits or a maximizing measure. -/
namespace Rigidity
open Finset Real Filter
open scoped Classical Topology
noncomputable section
variable {k n : ℕ} {L : SplitRows k} {p : Prices k} {u v w : Slot k}
  {I : Type} {A : I → Type} {M : SpectralRows I A} {c : I → ℝ} {z s d : ℝ}

structure MemoryImage (M : SpectralRows I A) (L : SplitRows k) (p : Prices k) where
  state : Slot k → I
  action : ∀ v, A (state v)
  child : ∀ v w, directSplit L v w →
    M.next (state v) (action v) (L.bit (L.left w) v) = state w
  cheap : ∀ v w, directSplit L v w →
    M.ratio (state v) (action v) (L.bit (L.left w) v) * p v ≤ p w

def memoryEmbedding (M : SpectralRows I A) :=
  ∀ {k : ℕ}, 2 ≤ k → ∀ (L : SplitRows k) (p : Prices k), canonicalRows L →
    SharpSeries L 1 p → beta k = 1/(1+∑ i, p i) → Nonempty (MemoryImage M L p)

def memoryChildren (L : SplitRows k) (v : Slot k) := univ.filter (directSplit L v)

theorem memory_children_sum (f : Slot k → ℝ) (L : SplitRows k)
    (v : Slot k) (hv : v.val = 0) :
    ∑ i, ∑ j ∈ memoryChildren L i, f j = ∑ j, f j - f v := by
  simp only [memoryChildren,sum_filter]
  have hz : ∑ j, (if j = v then f j else 0) = f v := by simp
  rw [sum_comm,←hz,←sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  by_cases he : j = v
  · subst j
    have hh (i) : ¬directSplit L i v := fun h =>
      (show i.val < v.val from h.1.1).not_ge (by omega)
    simp [hh]
  obtain ⟨i,hi⟩ := lowerOrder_parent (v:=j)
    (by by_contra! h; exact he (Fin.ext (by omega))) L
  rw [sum_eq_single i,ite_eq_left hi,ite_eq_right he,sub_zero]
  · exact fun a _ ha => ite_eq_right fun h => ha (h.unique hi)
  simp

theorem MemoryImage.row (D : MemoryImage M L p) (hc : canonicalRows L)
    (hp : ∀ v, 0 < p v) (hs : 0 < s) (hv : ∀ x, 0 < c x) (i : Slot k) :
    ∑ j ∈ memoryChildren L i, (p j)^(-s)*c (D.state j) ≤
      (p i)^(-s) * M.row s c (D.state i) (D.action i) := by
  let b (j : Slot k) := L.bit (L.left j) i
  have hi : Set.InjOn b (memoryChildren L i) := by
    intro j hj l hl he
    have hj' := (mem_filter.mp hj).2
    have hl' := (mem_filter.mp hl).2
    exact by_contra fun hn => hj'.2
      ⟨l,hl'.1,hl'.same_side hc hj'.1 he hn⟩
  have hu := M.pos (D.state i) (D.action i)
  rw [SpectralRows.row,mul_sum]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg
    (subset_univ ((memoryChildren L i).image b)) (fun j _ _ =>
      mul_nonneg (rpow_nonneg (hp i).le _) (mul_nonneg (rpow_nonneg (hu j).le _) (hv _).le)))
  rw [sum_image hi]
  refine sum_le_sum fun j hj => ?_
  have hh := (mem_filter.mp hj).2
  have h' := rpow_le_rpow_of_nonpos (mul_pos (hu (b j)) (hp i)) (D.cheap _ _ hh)
    (neg_nonpos.mpr hs.le)
  rw [mul_rpow (hu _).le (hp i).le,mul_comm] at h'
  rw [←mul_assoc,show M.next (D.state i) (D.action i) (b j) = D.state j from D.child _ _ hh]
  exact mul_le_mul_of_nonneg_right h' (hv _).le

end
end Rigidity
