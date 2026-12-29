import Rigidity.LowerOrderOrbit
namespace Rigidity
open Finset Filter
open scoped Classical Topology
noncomputable section
variable {k : ℕ} {L : SplitRows k} {p : Prices k} {A B : SplitSet k}
  {π : Equiv.Perm (Slot k)} {q : BitColumn k → ℝ} {v w : Slot k}

variable {n j : ℕ} {τ σ : Equiv.Perm (Slot k)} {p' : Prices k}

variable {a : Prices k} {r : ℕ}

structure LowerSupport (a : Prices k) (r : ℕ) where
  idx : Fin (r+1) ↪o Slot k
  pos : ∀ i, 0 < a (idx i)
  last : ∀ j, j ≤ idx (Fin.last r)
  total : ∀ f : Prices k, ∑ i, a (idx i)*f (idx i) = ∑ j, a j*f j

theorem lowerSupport_exists (hk : 2 ≤ k) {D : LowerTable L τ π p}
    (ha : lowerEquation D.M a) (ha' : ∀ i, 0 ≤ a i) :
    ∃ r, Nonempty (LowerSupport a r) := by
  let j : Slot k := ⟨k-2,by omega⟩
  have hj : ∀ i, i ≤ j := fun i => show i.val ≤ k-2 by omega
  let S := univ.filter (fun i => 0 < a i)
  have hs : j ∈ S := mem_filter.mpr ⟨mem_univ _,D.triangular.last ha j hj⟩
  let r := S.card-1
  have he : S.card = r+1 := by
    have ht := card_pos.mpr (show S.Nonempty from ⟨j,hs⟩)
    unfold r
    omega
  let f := S.orderEmbOfFin he
  have hf : Set.range f = ↑S := S.range_orderEmbOfFin he
  have hh (i) : f i ∈ S := S.orderEmbOfFin_mem he i
  refine ⟨r,⟨⟨f,fun i => (mem_filter.mp (hh i)).2,?_,?_⟩⟩⟩
  · obtain ⟨i,hi⟩ := (show j ∈ Set.range f by rw [hf]; exact hs)
    exact fun u => (hj u).trans (hi ▸ f.monotone (Fin.le_last i))
  intro g
  have hu : univ.image f = S := by
    ext u;simpa using Set.ext_iff.mp hf u
  have he' : ∑ i, a (f i)*g (f i) = ∑ i ∈ univ.image f, a i*g i :=
    by rw [sum_image f.injective.injOn]
  rw [he',hu]
  refine sum_subset (subset_univ S) fun i _ h => ?_
  have hi := (ha' i).antisymm (by simpa [S] using h)
  rw [←hi,zero_mul]

namespace LowerSupport
variable (F : LowerSupport a r) (D : LowerTable L τ π p)

def weight (i : Fin (r+1)) := beta k / 10 * a (F.idx i)

theorem weight_pos (hk : 2 ≤ k) (i : Fin (r+1)) : 0 < F.weight i :=
  mul_pos (div_pos (beta_regular hk).1 (by norm_num)) (F.pos _)

theorem allWeight (hm : beta k * ∑ i, a i ≤ 5/2) :
    beta k / 20 + ∑ i, F.weight i ≤ 1 := by
  have h := F.total (fun _ => 1)
  simp only [mul_one] at h
  have hk : 2 ≤ k := by
    have h' := (F.idx 0).isLt
    omega
  simp only [weight,←mul_sum,h]
  linarith [(beta_regular hk).2]

theorem contribution (ha : lowerEquation D.M a) (v : Slot k) :
    ∑ i, F.weight i * D.M (F.idx i) v = beta k / 10 := by
  simp only [weight,mul_assoc,←mul_sum]
  rw [F.total (fun j => D.M j v),ha,mul_one]

theorem complete (τ : Equiv.Perm (Slot k)) : lowerStage τ (F.idx (Fin.last r)) = univ := by
  ext j; simp [F.last]

end LowerSupport

end
end Rigidity
