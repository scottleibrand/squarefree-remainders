import Nested
noncomputable section
open MeasureTheory Set Filter Topology StickFour
namespace Peaks

/-- Each corner moves both ends of every subset-sum interval inward.
The extra slack in s may also be discarded. -/
lemma score_inward (ps qs : List ℝ) (le : List.Forall₂ (· ≤ ·) ps qs)
    {s t x y u v : ℝ} (ux : u ≤ x) (vy : v ≤ y)
    (xu : t+qs.sum-u ≤ s+ps.sum-x) (yv : t+qs.sum-v ≤ s+ps.sum-y) :
    score t qs u v ≤ score s ps x y := by
  induction le generalizing x y u v with
  | nil =>
    simp only [List.sum_nil,add_zero] at xu yv
    rw [score,score,roof,roof]
    exact mul_le_mul_of_nonneg_left (max_le_max le_rfl
      (min_le_min (min_le_min ux vy) (min_le_min xu yv))) (by norm_num)
  | @cons p q ps qs hp _ ih =>
    simp only [List.sum_cons] at xu yv
    rw [score,score]
    have a : t+qs.sum-u ≤ s+ps.sum-x := by linarith
    have b : t+qs.sum-v ≤ s+ps.sum-y := by linarith
    have c : t+qs.sum-(u-q) ≤ s+ps.sum-(x-p) := by linarith
    have d : t+qs.sum-(v-q) ≤ s+ps.sum-(y-p) := by linarith
    exact add_le_add (add_le_add (ih ux vy a b)
      (ih (sub_le_sub ux hp) (sub_le_sub vy hp) c d))
      (add_le_add (ih ux (sub_le_sub vy hp) a d)
        (ih (sub_le_sub ux hp) vy c b))

def residual (ps : List ℝ) := 1-ps.sum

theorem marked_antitone {ps qs : List ℝ} (le : List.Forall₂ (· ≤ ·) ps qs) (x : ℝ) :
    score (residual qs) qs x x ≤ score (residual ps) ps x x := by
  apply score_inward ps qs le le_rfl le_rfl <;> unfold residual <;> linarith

def corner (lo hi : List ℝ) (b x : ℝ) :=
  max (residual hi*b) (score (residual hi) hi x x) -
    score (residual lo) lo (1/2) (1/2)

theorem corner_le {lo ps hi : List ℝ} (lower : List.Forall₂ (· ≤ ·) lo ps)
    (upper : List.Forall₂ (· ≤ ·) ps hi) {b : ℝ} (hb : 0 ≤ b) (hm : b ≤ moment)
    (hr : 0 ≤ residual hi) (x : ℝ) :
    corner lo hi b x ≤ offer (residual ps) ps x := by
  have hsum : ps.sum ≤ hi.sum := by
    clear lower hr
    induction upper with
    | nil => exact le_rfl
    | cons h _ ih => simp only [List.sum_cons]; exact add_le_add h ih
  have r : residual hi ≤ residual ps := sub_le_sub_left hsum _
  exact sub_le_sub (max_le_max (mul_le_mul r hm hb (hr.trans r))
    (marked_antitone upper x)) (marked_antitone lower (1/2))

#print axioms marked_antitone
#print axioms corner_le
end Peaks
