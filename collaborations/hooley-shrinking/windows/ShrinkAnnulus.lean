import ShrinkBands

/-! Consecutive triangular multipliers leak at zero. Instead difference
the flat-topped multipliers, and recover positivity by convex averaging. -/
noncomputable section
open Filter Topology Real CenterWindow DeltaLimit Finset
namespace Shrink

def flat (x : ℝ) (i n : ℕ) (a : ℝ) := 2 * height x (i+1) n a - height x i n a
def ann (x : ℝ) (i n : ℕ) (a : ℝ) := flat x (i+1) n a - flat x i n a

def mask (u : ℝ) := 2 * Tent.tent (u/2) - Tent.tent u
def symbol (u : ℝ) := mask (u/2) - mask u

lemma flat_near {u : ℝ} (hu : |u| ≤ 1) : mask u = 1 := by
  unfold mask Tent.tent
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2),
    max_eq_left (by linarith : 0 ≤ 1-|u|/2),max_eq_left (by linarith : 0 ≤ 1-|u|)]
  ring

lemma flat_far {u : ℝ} (hu : 2 ≤ |u|) : mask u = 0 := by
  unfold mask Tent.tent
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2),
    max_eq_right (by linarith : 1-|u|/2 ≤ 0),max_eq_right (by linarith : 1-|u| ≤ 0)]
  ring

theorem annulus {u : ℝ} (hu : symbol u ≠ 0) : 1 < |u| ∧ |u| < 4 := by
  unfold symbol at hu
  have e : |u/2| = |u|/2 := by rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
  constructor
  · by_contra! h
    exact hu (sub_eq_zero.mpr ((flat_near (show |u/2| ≤ 1 by linarith)).trans (flat_near h).symm))
  · by_contra! h
    exact hu (sub_eq_zero.mpr ((flat_far (show 2 ≤ |u/2| by linarith)).trans
      (flat_far (by linarith)).symm))

def costD (i : ℕ) := 2*slope (i+2) + 3*slope (i+1) + slope i

lemma ann_osc {x a b : ℝ} (hx : 1 < x) (i n : ℕ) (hab : |a-b| ≤ 1)
    {F : ℝ → ℕ → ℕ → ℝ} (h : ∀ y, |ann x i n y| ≤ F x i n) :
    ann x i n a - ann x i n b ≤ clip F costD x i n := by
  apply le_min
  · linarith only [(abs_le.mp (h a)).2,(abs_le.mp (h b)).1]
  · have ba : |b-a| ≤ 1 := by rwa [abs_sub_comm]
    unfold ann flat costD
    simp only [add_div,add_mul,mul_div_assoc,mul_assoc]
    linarith only [move hx (i+2) n hab,move hx (i+1) n ba,move hx i n hab]

def first (x : ℝ) (n : ℕ) :=
  (2*slope 1 + slope 0) / (log x)^2 * tau n

theorem osc_flat {x a b : ℝ} (hx : 1 < x) (m n : ℕ) (hab : |a-b| ≤ 1)
    {F : ℝ → ℕ → ℕ → ℝ} (h : ∀ i < m, ∀ y, |ann x i n y| ≤ F x i n) :
    height x m n a - height x m n b ≤ first x n + ∑ i ∈ range m, clip F costD x i n := by
  have ba : |b-a| ≤ 1 := by rwa [abs_sub_comm]
  have init : flat x 0 n a - flat x 0 n b ≤ first x n := by
    unfold flat first
    rw [add_div,add_mul,mul_div_assoc,mul_assoc]
    linarith only [move hx 1 n hab,move hx 0 n ba]
  induction m with
  | zero =>
    rw [range_zero,sum_empty,add_zero]
    have y := move hx 0 n hab
    exact y.trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (le_add_of_nonneg_left (mul_nonneg (by norm_num) (slope_pos 1))) (sq_nonneg _))
      (Nat.cast_nonneg _))
  | succ m ih =>
    have a1 := ih (fun i hi => h i (by omega))
    have s := sum_le_sum (s:=range m) (fun i hi =>
      ann_osc hx i n hab (F:=F) (h i (by have := mem_range.mp hi; omega)))
    rw [sum_sub_distrib] at s
    unfold ann at s
    rw [sum_range_sub (fun i => flat x i n a),sum_range_sub (fun i => flat x i n b)] at s
    have d := h m (Nat.lt_succ_self m) 0
    have e : 0 ≤ clip F costD x m n := by
      have z := (abs_nonneg _).trans d
      have t : 0 ≤ tau n := Nat.cast_nonneg _
      have y := slope_pos (m+2)
      have w := slope_pos (m+1)
      have v := slope_pos m
      unfold clip costD
      exact le_min (by positivity) (by positivity)
    rw [sum_range_succ]
    unfold flat at s init
    linarith only [init,s,a1,e]

#print axioms annulus
#print axioms osc_flat
end Shrink
