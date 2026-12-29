import Rigidity.Multiplicity
import Rigidity.RateTheorem
namespace Rigidity
open Finset Real Filter
open scoped Classical Topology
noncomputable section

variable {k r : ℕ}

variable {L : SplitRows k} {u v w : Slot k}

def lowerChildren (L : SplitRows k) (v : Slot k) := univ.filter (directSplit L v)

def lowerSide (L : SplitRows k) (v u : Slot k) := L.bit (L.left u) v

theorem lower_between_false (hc : canonicalRows L) (hu : directSplit L v u)
    (hl : v < w) (hr : w < u) : lowerSide L w u = false := by
  by_contra h
  have hh : lowerSide L w u = true := by simpa using h
  have he := hc _ _ hh
  exact hu.2 ⟨w,⟨hl,fun j hj => (hu.1.2 j hj).trans (he j (hj.trans hl))⟩,
    ⟨hr,fun j hj => (he j hj).symm⟩⟩

theorem lower_same_side (hc : canonicalRows L) (hu : directSplit L v u)
    (hw : directSplit L v w) (he : lowerSide L v u = lowerSide L v w) (h : u < w) : False := by
  refine hw.2 ⟨u,hu.1,⟨h,fun j hj => ?_⟩⟩
  rcases lt_trichotomy j v with e|e|e
  · exact (hu.1.2 j e).symm.trans (hw.1.2 j e)
  · exact e.symm ▸ he
  exact (lower_between_false hc hu e hj).trans (lower_between_false hc hw e (hj.trans h)).symm

theorem lower_side_inj (hc : canonicalRows L) (v : Slot k) :
    Set.InjOn (lowerSide L v) (lowerChildren L v : Set (Slot k)) := by
  intro u hu w hw h
  have hu' := (mem_filter.mp hu).2
  have hw' := (mem_filter.mp hw).2
  exact le_antisymm (le_of_not_gt (lower_same_side hc hw' hu' h.symm))
    (le_of_not_gt (lower_same_side hc hu' hw' h))

theorem lower_arity (hc : canonicalRows L) (v : Slot k) : (lowerChildren L v).card ≤ 2 := by
  rw [←card_image_of_injOn (lower_side_inj hc v)]
  simpa using card_le_univ ((lowerChildren L v).image (lowerSide L v))

def lowerChildLimit (L : SplitRows k) (A : SplitSet k) (v : Slot k) :=
  (10987:ℝ)/10000 - (2027:ℝ)/10000 * ((lowerChildren L v ∩ A).card : ℝ)

theorem lower_child_score {A : SplitSet k} {τ : Equiv.Perm (Slot k)} {q : BitColumn k → ℝ}
    (hc : canonicalRows L) (hv : v ∈ A) (hq : q ∈ probVectors (BitColumn k))
    (hτ : ∀ i j, splitAncestor L i j → τ i < τ j)
    (hl : ∀ j ∈ A, ∀ x, 0 < q x → branchLaw (childFree L A j false x)
      (childFree L A j true x) (retainedAtoms L τ q A j x)) :
    retainedScore L τ q A v ≤ lowerChildLimit L A v := by
  let S := lowerChildren L v ∩ A
  let B := S.image (lowerSide L v)
  let f (b : Bool) (x : BitColumn k) := freeCount (childFree L A v b x)
  have h (b : Bool) : (∑ x, q x * f b x) + (if b ∈ B then 1/2 else 0) ≤ 1 := by
    split
    · rename_i hb
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hb
      obtain ⟨hd,ha⟩ := mem_inter.mp hu
      have h' : splitAncestor L v u := (mem_filter.mp hd).2.1
      have h : ∑ x, q x * f (lowerSide L v u) x ≤ 1/2 :=
        childFree.bound h' ha hq hτ (hl u ha)
      linarith
    rw [add_zero]
    refine le_trans (sum_le_sum (g := q) ?_) hq.2.le
    exact fun x _ => mul_le_of_le_one_right (hq.1 x) (by unfold f freeCount; split <;> norm_num)
  have hi : (∑ b : Bool, if b ∈ B then (1:ℝ)/2 else 0) = (S.card:ℝ)/2 := by
    rw [←sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul]
    unfold B
    rw [card_image_of_injOn ((lower_side_inj hc v).mono (by
      intro u hu; exact (mem_inter.mp hu).1))]
    ring
  have he := sum_le_sum (s := univ) fun b _ => h b
  rw [sum_add_distrib,hi] at he
  simp only [Fintype.sum_bool] at he
  rw [retainedScore_eq hq.1 hv]
  refine le_trans (sum_le_sum (g := fun x => q x *
    ((2*log 2-log 3)+(f false x+f true x)*(log 3-log 2))) ?_) ?_
  · intro x _
    rcases (hq.1 x).eq_or_lt with e|e
    · simp [←e]
    exact mul_le_mul_of_nonneg_left (hl v hv x e).bounds.1 e.le
  have hp : 0 ≤ log 3-log 2 := by linarith [log_three_gt_d9,log_two_lt_d9]
  have hc' : (2027:ℝ)/10000 ≤ (log 3-log 2)/2 := by linarith [log_three_gt_d9,log_two_lt_d9]
  simp_rw [mul_add, ←mul_assoc]
  rw [sum_add_distrib,←sum_mul,hq.2,←sum_mul]
  simp_rw [mul_add,sum_add_distrib]
  change _ ≤ 10987/10000 - 2027/10000 * (S.card:ℝ)
  linarith [mul_le_mul_of_nonneg_right he hp,
    mul_le_mul_of_nonneg_right hc' (Nat.cast_nonneg (α := ℝ) S.card),log_three_lt_d9]

end
end Rigidity
