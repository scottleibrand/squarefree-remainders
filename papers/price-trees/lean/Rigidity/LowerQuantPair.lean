import Rigidity.LowerQuantJoint
namespace Rigidity
open Finset Real Filter
open scoped Classical Topology
noncomputable section

variable {k r : ℕ}

variable {L : SplitRows k} {A : SplitSet k} {v u w : Slot k} {τ : Equiv.Perm (Slot k)}
    {q : BitColumn k → ℝ}

def lowerPairLimit (L : SplitRows k) (A : SplitSet k) (v : Slot k) :=
  lowerChildLimit L A v - (if (lowerChildren L v ∩ A).card = 2 then (717:ℝ)/10000 else 0)

theorem lower_joint_score (hv : v ∈ A) (hq : q ∈ probVectors (BitColumn k))
    (ht : ∀ i j, splitAncestor L i j → τ i < τ j)
    (hl : ∀ j ∈ A, ∀ x, 0 < q x → branchLaw (childFree L A j false x)
      (childFree L A j true x) (retainedAtoms L τ q A j x))
    (ha : u ∈ lowerChildren L v ∩ A) (hb : w ∈ lowerChildren L v ∩ A)
    (hne : lowerSide L v u ≠ lowerSide L v w) (he : τ u < τ w) :
    retainedScore L τ q A v ≤ 6216/10000 := by
  obtain ⟨hu,ha⟩ := mem_inter.mp ha
  obtain ⟨hw,hb⟩ := mem_inter.mp hb
  rw [retainedScore_eq hq.1 hv]
  refine le_trans ?_ (lower_joint_idle hq ht hl ha hb he)
  refine sum_le_sum fun x _ => ?_
  rcases (hq.1 x).eq_or_lt with hx|hx
  · simp [←hx]
  refine mul_le_mul_of_nonneg_left ?_ hx.le
  have hf := @lower_idle_of_free k L A v u (mem_filter.mp hu).2.1 ha x
  have hg := @lower_idle_of_free k L A v w (mem_filter.mp hw).2.1 hb x
  have hh : branchLaw (childFree L A v (lowerSide L v u) x)
      (childFree L A v (lowerSide L v w) x) (retainedAtoms L τ q A v x) := by
    cases hu' : lowerSide L v u <;> cases hw' : lowerSide L v w <;> try exact (hne (hu'.trans hw'.symm)).elim
    · exact hl v hv x hx
    simpa only [branchLaw,and_comm,or_comm] using hl v hv x hx
  exact lower_joint_point hh hf hg

theorem lower_pair_score (hc : canonicalRows L) (hv : v ∈ A)
    (hq : q ∈ probVectors (BitColumn k))
    (hτ : ∀ i j, splitAncestor L i j → τ i < τ j)
    (hl : ∀ j ∈ A, ∀ x, 0 < q x → branchLaw (childFree L A j false x)
      (childFree L A j true x) (retainedAtoms L τ q A j x)) :
    retainedScore L τ q A v ≤ lowerPairLimit L A v := by
  unfold lowerPairLimit
  split
  · rename_i h
    obtain ⟨i,j,hn,hs⟩ := card_eq_two.mp h
    have hi : i ∈ lowerChildren L v ∩ A := by rw [hs]; simp
    have hj : j ∈ lowerChildren L v ∩ A := by rw [hs]; simp
    have hne : lowerSide L v i ≠ lowerSide L v j :=
      fun e => hn (lower_side_inj hc v (mem_inter.mp hi).1 (mem_inter.mp hj).1 e)
    rw [lowerChildLimit,h]
    norm_num
    rcases lt_or_gt_of_ne (τ.injective.ne hn) with he|he
    · linarith [lower_joint_score hv hq hτ hl hi hj hne he]
    linarith [lower_joint_score hv hq hτ hl hj hi hne.symm he]
  rw [sub_zero]
  exact lower_child_score hc hv hq hτ hl

end
end Rigidity
