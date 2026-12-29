import Rigidity.LowerQuantSchedule

namespace Rigidity
open Finset Real Filter
open scoped Classical Topology
noncomputable section

variable {k r : ℕ}

section
open LowerPlan

variable (P : LowerPlan k r) (v : Slot k)


def LowerPlan.stage (i : Fin (r+1)) := gradeTime P.toGradeData i

theorem LowerPlan.stage_bounds (i : Fin (r+1)) : P.b ≤ P.stage i ∧ P.stage i ≤ 1 := by
  unfold stage gradeTime
  refine ⟨le_add_of_nonneg_right (sum_nonneg ?_), le_trans (add_le_add_right
    (sum_le_sum (s := univ) (g := P.w) ?_) _) P.total⟩
  all_goals intro j _; split <;> simp [P.hw]

theorem LowerPlan.stage_le {i : Fin (r+1)} (hv : v ∈ P.A i) : P.stage i ≤ P.activation v := by
  unfold stage gradeTime activation
  apply add_le_add_right
  apply sum_le_sum
  intro j _
  by_cases h : i ≤ j
  · simp [duration,h,P.grows h hv]
  unfold duration
  split_ifs <;> simp_all only [le_refl,P.hw]

theorem LowerPlan.stage_le_first {i : Fin (r+1)} (hb : ¬ splitBottom P.L v (P.A i)) :
    P.stage i ≤ P.firstChild v := by
  unfold splitBottom at hb
  push Not at hb
  obtain ⟨w,hw,hd⟩ := hb
  exact (P.stage_le w hw).trans (P.child v w hd)

theorem LowerPlan.first_le_stage {i : Fin (r+1)} (hb : splitBottom P.L v (P.A i)) :
    P.firstChild v ≤ P.stage i := by
  unfold firstChild stage gradeTime
  apply add_le_add_right
  apply sum_le_sum
  intro j _
  rcases le_total i j with h|h
  · simp only [rem,duration,h,↓reduceIte]
    split_ifs <;> simp [P.hw]
  have hb' : splitBottom P.L v (P.A j) := fun w hw => hb w (P.grows h hw)
  simp only [rem,hb',↓reduceIte]
  split <;> simp [P.hw]

theorem LowerPlan.duration_nonneg (i : Fin (r+1)) : 0 ≤ P.duration v i := by
  unfold duration; split <;> simp [P.hw]

theorem LowerPlan.first_bounds : P.b ≤ P.firstChild v ∧ P.firstChild v ≤ P.activation v / 2 := by
  refine ⟨le_add_of_nonneg_right (sum_nonneg ?_),by linarith [P.shrink v]⟩
  intro i _
  unfold rem; split <;> simp [duration_nonneg]

theorem LowerPlan.below_width (x : ℝ) (h : P.b ≤ x) :
    P.b + ∑ i, (if P.stage i < x then P.duration v i else 0) ≤ x := by
  let S := univ.filter fun i => P.stage i < x
  by_cases hh : S.Nonempty
  · obtain ⟨i,hi,hi'⟩ := S.exists_min_image id hh
    refine le_trans ?_ (mem_filter.mp hi).2.le
    change _ ≤ P.b + ∑ j, if i ≤ j then P.w j else 0
    apply add_le_add_right
    apply sum_le_sum
    intro j _
    by_cases hj : P.stage j < x
    · have hle : i ≤ j := hi' _ (mem_filter.mpr ⟨mem_univ _,hj⟩)
      simp only [duration,hj,hle,↓reduceIte]
      split <;> simp [P.hw]
    simp only [hj,↓reduceIte]
    split <;> simp [P.hw]
  have hn (i) : ¬ P.stage i < x := fun h' => hh ⟨i,mem_filter.mpr ⟨mem_univ _,h'⟩⟩
  simp [hn,h]

theorem LowerPlan.top_width :
    P.activation v/4 ≤
      ∑ i, if 3/4 * P.activation v ≤ P.stage i then P.duration v i else 0 := by
  have hi := P.below_width v (3/4 * P.activation v) (by linarith [(P.first_bounds v).1,P.shrink v,P.boundary])
  have h :
      (∑ i, if 3/4 * P.activation v ≤ P.stage i then P.duration v i else 0)
       + (∑ i, if P.stage i < 3/4 * P.activation v then P.duration v i else 0)
      = P.activation v - P.b := by
    rw [← sum_add_distrib]
    conv_rhs => rw [activation,add_sub_cancel_left]
    refine sum_congr rfl fun i _ => ?_
    rcases lt_or_ge (P.stage i) (3/4 * P.activation v) with ht|ht
    · simp [ht,ht.not_ge]
    simp [ht,ht.not_gt]
  linarith

end

end
end Rigidity
