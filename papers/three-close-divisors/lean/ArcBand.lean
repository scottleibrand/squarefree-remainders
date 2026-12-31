import ArcValues

/-! Exact outward rounding rules on a fixed decimal grid. Coordinates
are natural, so the subtraction rule has to certify its lower bound. -/
noncomputable section
open Real Set
namespace AiryODE.Arc

variable {x y : ℝ} {a b c d l u : ℕ}
theorem sc_pos : 0 < (scale:ℝ) := by norm_num [scale]
theorem num_nn (a : ℕ) : 0 ≤ num a := by unfold num;positivity
theorem num_pos (h : 0 < a) : 0 < num a := div_pos (Nat.cast_pos.mpr h) sc_pos

namespace Band

theorem nn (v : Band x a b) : 0 ≤ x := (num_nn _).trans v.1
theorem pos (v : Band x a b) (h : 0 < a) : 0 < x := (num_pos h).trans_le v.1
theorem one : Band 1 scale scale := by
  rw [Band,num,div_self sc_pos.ne'];exact ⟨le_rfl,le_rfl⟩

theorem mul (v : Band x a b) (w : Band y c d) (l u : ℕ)
    (h : l*scale ≤ a*c ∧ b*d ≤ u*scale) : Band (x*y) l u := by
  refine ⟨le_trans ?_ (mul_le_mul v.1 w.1 (num_nn _) v.nn),
    (mul_le_mul v.2 w.2 w.nn (num_nn _)).trans ?_⟩
  · unfold num
    rw [div_mul_div_comm,div_le_div_iff₀ sc_pos (mul_pos sc_pos sc_pos),← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast h.1) sc_pos.le
  · unfold num
    rw [div_mul_div_comm,div_le_div_iff₀ (mul_pos sc_pos sc_pos) sc_pos,← mul_assoc (u:ℝ)]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast h.2) sc_pos.le

theorem div (v : Band x a b) (w : Band y c d) (l u : ℕ)
    (h : 0 < c ∧ l*d ≤ a*scale ∧ b*scale ≤ u*c) : Band (x/y) l u := by
  have p := w.pos h.1
  rw [Band,le_div_iff₀ p,div_le_iff₀ p]
  refine ⟨(mul_le_mul_of_nonneg_left w.2 (num_nn _)).trans (le_trans ?_ v.1),
    v.2.trans (le_trans ?_ (mul_le_mul_of_nonneg_left w.1 (num_nn _)))⟩
  · unfold num
    rw [div_mul_div_comm,div_le_div_iff₀ (mul_pos sc_pos sc_pos) sc_pos,← mul_assoc (a:ℝ)]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast h.2.1) sc_pos.le
  · unfold num
    rw [div_mul_div_comm,div_le_div_iff₀ sc_pos (mul_pos sc_pos sc_pos),← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast h.2.2) sc_pos.le

theorem add (v : Band x a b) (w : Band y c d) (l u : ℕ)
    (h : l ≤ a+c ∧ b+d ≤ u) : Band (x+y) l u := by
  refine ⟨le_trans ?_ (add_le_add v.1 w.1),(add_le_add v.2 w.2).trans ?_⟩ <;>
    unfold num <;> rw [← add_div,div_le_div_iff_of_pos_right sc_pos]
  · exact_mod_cast h.1
  · exact_mod_cast h.2

theorem sub (v : Band x a b) (w : Band y c d) (l u : ℕ)
    (h : l+d ≤ a ∧ b ≤ u+c) : Band (x-y) l u := by
  rw [Band,le_sub_iff_add_le,sub_le_iff_le_add]
  refine ⟨(add_le_add le_rfl w.2).trans (le_trans ?_ v.1),
    v.2.trans (le_trans ?_ (add_le_add le_rfl w.1))⟩ <;>
    unfold num <;> rw [← add_div,div_le_div_iff_of_pos_right sc_pos]
  · exact_mod_cast h.1
  · exact_mod_cast h.2

theorem shift {C : ℝ} (v : Band x a b) (h : |y-x| ≤ C) (l u : ℕ)
    (p : num l + C ≤ num a ∧ num b + C ≤ num u) : Band y l u := by
  obtain ⟨e,f⟩ := abs_le.mp h
  exact ⟨by linarith only [p.1,e,v.1],by linarith only [p.2,f,v.2]⟩
end Band

#print axioms Band.mul
#print axioms Band.div
#print axioms Band.sub
#print axioms Band.shift
end AiryODE.Arc
