import Rigidity.ExchSubFree

/-! The linear part of the Bellman potential charges a processed vertex
for each unavailable free child on the remaining frontier. -/
namespace Rigidity
open Finset Real
open scoped Classical
noncomputable section
variable {k : ℕ} {L : SplitRows k} {p : Prices k} {A B : SplitSet k}
  {τ : Equiv.Perm (Slot k)} {μ : BitColumn k → ℝ} {v w : Slot k}
variable {c d e f : Prices k} {P Q U : SplitSet k} {a b t i j : ℕ} {r s l : ℝ}
variable {u : Slot k} {x y : BitColumn k}

def exchL (L : SplitRows k) (p : Prices k) (v : Slot k) :=
  ∑ i, if directSplit L i v then p i * log 2 else 0

def exchBase (L : SplitRows k) (p : Prices k) (v : Slot k) := 2 * p v * log 2 - exchL L p v

def exchLost (L : SplitRows k) (p : Prices k) (B : SplitSet k)
    (x : BitColumn k) (i j : Slot k) :=
  if directSplit L i j ∧ ¬ exchMerge L B j x then p i * log 2 else 0

def exchFront (L : SplitRows k) (p : Prices k) (A B : SplitSet k) (x : BitColumn k) :=
  ∑ i ∈ A \ B, ∑ j ∈ B, exchLost L p B x i j

def exchFreePay (L : SplitRows k) (p : Prices k) (B : SplitSet k) (v : Slot k)
    (x : BitColumn k) :=
  p v * log 2 * (freeCount (childFree L B v false x) + freeCount (childFree L B v true x))

theorem exchL_le (hp : lowerCone L p) : exchL L p v ≤ p v * log 2 := by
  have hl : 0 ≤ log 2 := log_nonneg (by norm_num)
  unfold exchL
  by_cases h : ∃ i, directSplit L i v
  · obtain ⟨i,hi⟩ := h
    rw [sum_eq_single i,ite_eq_left hi]
    · exact mul_le_mul_of_nonneg_right (by linarith [hp.2 i v hi.1,hp.1 i]) hl
    · intro j _ hj
      apply ite_eq_right
      intro g
      have ht : exchChain L (exchAnc L v) := exchAnc_chain
      have im := exchAnc_mem.mpr hi.1
      have jm := exchAnc_mem.mpr g.1
      rcases lt_or_gt_of_ne hj with e|e
      · exact g.2 ⟨_,ht.2 _ jm _ im e,hi.1⟩
      exact hi.2 ⟨_,ht.2 _ im _ jm e,g.1⟩
    · simp
  push Not at h
  simpa [h] using mul_nonneg (hp.1 v).le hl

theorem exchLost_side (hc : canonicalRows L) (h : exchSubStage L A B v) (p : Prices k)
    (b : Bool) (x : BitColumn k) :
    (∑ i ∈ B.erase v, if L.bit (L.left i) v = b then exchLost L p B x v i else 0) =
      p v * log 2 * (1 - freeCount (childFree L B v b x)) := by
  by_cases hg : childFree L B v b x
  · simp only [freeCount,hg,↓reduceIte,sub_self,mul_zero]
    refine sum_eq_zero fun i hi => ?_
    split
    · rename_i he
      apply ite_eq_right
      rintro ⟨hd,hn⟩
      apply hn
      rw [exchMerge_direct hc hd (mem_of_mem_erase hi),he]
      exact hg
    · rfl
  obtain ⟨i,hi,hd,he⟩ := h.direct hg
  have hi' := mem_of_mem_erase hi
  rw [sum_eq_single_of_mem i hi]
  · simp only [he,↓reduceIte,exchLost,hd,exchMerge_direct hc hd hi',hg,freeCount,
      not_false_eq_true,and_self,sub_zero,mul_one]
  intro j _ hj
  split
  · rename_i he'
    apply ite_eq_right
    rintro ⟨hd',_⟩
    exact hd'.2 ⟨i,hd.1,hd.same_side hc hd'.1 (he'.trans he.symm) hj⟩
  · rfl

theorem exchLost_step (hc : canonicalRows L) (h : exchSubStage L A B v) :
    (∑ i ∈ B.erase v, exchLost L p B x v i) =
      2 * p v * log 2 - exchFreePay L p B v x := by
  have h' := congrArg (fun g : Bool → ℝ => ∑ b, g b)
    (funext (fun b => exchLost_side hc h p b x))
  rw [sum_comm,Fintype.sum_bool] at h'
  simp only [sum_ite_eq,mem_univ,↓reduceIte] at h'
  unfold exchFreePay
  linarith

theorem exchFront_step (hc : canonicalRows L) (h : exchSubStage L A B v) :
    exchFront L p A (B.erase v) x =
      exchFront L p A B x + 2 * p v * log 2 - exchFreePay L p B v x -
        exchL L p v + (if exchMerge L B v x then exchL L p v else 0) := by
  have old (i : Slot k) :
      ∑ j ∈ B.erase v, exchLost L p (B.erase v) x i j =
        ∑ j ∈ B.erase v, exchLost L p B x i j := by
    exact sum_congr rfl fun j hj => by rw [exchLost,exchLost,h.merge hj]
  have last : (∑ i ∈ A \ B, exchLost L p B x i v) =
      exchL L p v - (if exchMerge L B v x then exchL L p v else 0) := by
    by_cases hm : exchMerge L B v x
    · simp [exchLost,hm]
    simp only [exchLost,hm,not_false_eq_true,and_true,↓reduceIte,sub_zero,exchL]
    exact sum_subset (subset_univ _) fun i _ hi =>
      ite_eq_right (fun g => hi (h.old g.1))
  have eq (i : Slot k) : (∑ j ∈ B.erase v, exchLost L p B x i j) =
      (∑ j ∈ B, exchLost L p B x i j) - exchLost L p B x i v :=
    eq_sub_of_add_eq (sum_erase_add _ _ h.mem)
  unfold exchFront
  rw [h.erase,sum_insert h.not_old,old,exchLost_step hc h]
  simp only [old,eq,sum_sub_distrib,last]
  ring

theorem exchFront_congr (g : pressLetters L B x y) :
    exchFront L p A B x = exchFront L p A B y := by
  refine sum_congr rfl fun _ _ => sum_congr rfl fun j hj => ?_
  rw [exchLost,exchLost,exchMerge,exchMerge,exchBoth_congr _ g,g j hj]

end
end Rigidity
