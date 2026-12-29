import Rigidity.CutTree
import Rigidity.TreeTable
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! At s = 27/76 a rational vector is strictly expanded in every row. -/
namespace Rigidity
open Real Filter
noncomputable section

def testPower : ℝ := 27/76

def massUnit : Suffix → ℝ
  | (false,false) => 9960
  | (false,true) => 10000
  | (true,false) => 9957
  | (true,true) => 10000

def edgeFloor (a : Suffix) (b : Bool) : ℝ :=
  (match a, b with
  | (false,false), false => 53295
  | (false,false), true  => 46569
  | (false,true),  false => 53773
  | (false,true),  true  => 46512
  | (true,false),  false => 53217
  | (true,false),  true  => 46621
  | (true,true),   false => 53716
  | (true,true),   true  => 46564) / 100000

theorem edge_table (a : Suffix) (b : Bool) :
    edge a b =
      ((treeRatios[4*a.1.toNat + 2*a.2.toNat + b.toNat]?.getD 0 : ℕ) : ℝ) / treeDen := by
  rcases a with ⟨i,j⟩
  cases i <;> cases j <;> cases b <;> norm_num [treeRatios, treeDen, edge]

theorem edge_bounds (a : Suffix) (b : Bool) :
    0 < edge a b ∧ edge a b < 1/2 := by
  rcases a with ⟨i,j⟩
  cases i <;> cases j <;> cases b <;> norm_num [edge]

theorem mass_bounds (a : Suffix) : 0 < massUnit a ∧ massUnit a ≤ 10000 := by
  rcases a with ⟨i,j⟩
  cases i <;> cases j <;> norm_num [massUnit]

set_option maxHeartbeats 800000 in
theorem edgeFloor_cert (a : Suffix) (b : Bool) :
    edgeFloor a b ≤ edge a b ^ testPower := by
  have he := (edge_bounds a b).1
  apply le_of_pow_le_pow_left₀ (by decide : (76:ℕ) ≠ 0) (by positivity)
  rw [← rpow_mul_natCast he.le, show testPower * (↑(76:ℕ) : ℝ) = ↑(27:ℕ) by
    norm_num [testPower], rpow_natCast]
  rcases a with ⟨i,j⟩
  cases i <;> cases j <;> cases b <;> norm_num [edge, edgeFloor]

theorem mass_expands (a : Suffix) :
    massUnit a < edge a false ^ testPower * massUnit (a.2,false) +
      edge a true ^ testPower * massUnit (a.2,true) := by
  refine lt_of_lt_of_le ?_ (add_le_add
    (mul_le_mul_of_nonneg_right (edgeFloor_cert a false) (mass_bounds (a.2,false)).1.le)
    (mul_le_mul_of_nonneg_right (edgeFloor_cert a true) (mass_bounds (a.2,true)).1.le))
  rcases a with ⟨i,j⟩
  cases i <;> cases j <;> norm_num [massUnit,edgeFloor]

theorem cut_exists {B : ℝ} (hB : 0 < B) (a : Suffix) {t : ℝ} (ht : 0 < t) :
    ∃ T, cutoff B T a t := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (t/B) (by norm_num : (1:ℝ) < 2)
  rw [div_lt_iff₀ hB] at hn
  induction n generalizing a t with
  | zero => exact ⟨.leaf,by simpa [cutoff] using hn⟩
  | succ n ih =>
    by_cases hh : t < B
    · exact ⟨.leaf,hh⟩
    have small (b : Bool) : t * edge a b < 2^n * B := by
      rw [pow_succ] at hn
      linarith [mul_lt_mul_of_pos_left (edge_bounds a b).2 ht]
    obtain ⟨L,hL⟩ := ih (a.2,false) (mul_pos ht (edge_bounds a false).1) (small false)
    obtain ⟨R,hR⟩ := ih (a.2,true) (mul_pos ht (edge_bounds a true).1) (small true)
    exact ⟨.fork L R,le_of_not_gt hh,hL,hR⟩

theorem cut_mass {B : ℝ} {T : BinaryTree} {a : Suffix} {t : ℝ}
    (ht : 0 < t) (hc : cutoff B T a t) :
    t ^ testPower * massUnit a ≤ (leafCount T : ℝ) * (B ^ testPower * 10000) := by
  induction T generalizing t a with
  | leaf =>
    change t < B at hc
    rw [leafCount, Nat.cast_one, one_mul]
    exact mul_le_mul (rpow_le_rpow ht.le hc.le (by norm_num [testPower]))
      (mass_bounds a).2 (mass_bounds a).1.le (by have := ht.trans hc; positivity)
  | fork l r hl hr =>
    rw [cutoff] at hc
    have h0 := hl (mul_pos ht (edge_bounds a false).1) hc.2.1
    have h1 := hr (mul_pos ht (edge_bounds a true).1) hc.2.2
    rw [mul_rpow ht.le (edge_bounds a false).1.le] at h0
    rw [mul_rpow ht.le (edge_bounds a true).1.le] at h1
    rw [leafCount, Nat.cast_add, add_mul]
    exact le_trans (mul_le_mul_of_nonneg_left (mass_expands a).le
      (by positivity : 0 ≤ t ^ testPower)) (by
        rw [mul_add, ← mul_assoc, ← mul_assoc]
        exact add_le_add h0 h1)

/-- Splitting to a finite level suffices, with no upper bound on k. -/
theorem cut_for_every_k {k : ℕ} (hk : 2 ≤ k) :
    ∃ T, rootCut ((1/2) * (k:ℝ)^(-(76/27 : ℝ))) T ∧ k ≤ leafCount T := by
  have hk1 : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have hk0 : (0:ℝ) < k := lt_of_lt_of_le zero_lt_one hk1
  let B := (1/2:ℝ) * (k:ℝ)^(-(76/27 : ℝ))
  have hB : 0 < B := by unfold B; positivity
  have hc : B ≤ 1/2 := by
    unfold B
    linarith [rpow_le_one_of_one_le_of_nonpos hk1 (by norm_num : -(76/27:ℝ) ≤ 0)]
  obtain ⟨T,ht⟩ := cut_exists hB (false,true) (show (0:ℝ) < 1/2 by norm_num)
  refine ⟨T, ⟨hB,hc,ht⟩, ?_⟩
  have hm := cut_mass (by norm_num : (0:ℝ) < 1/2) ht
  have he : B ^ testPower = (1/2:ℝ) ^ testPower * (k:ℝ)⁻¹ := by
    unfold B
    rw [mul_rpow (by norm_num) (by positivity), ← rpow_mul hk0.le,
      show -(76/27 : ℝ) * testPower = -1 by norm_num [testPower], rpow_neg_one]
  rw [he,massUnit] at hm
  have hh : (k:ℝ) ≤ (leafCount T : ℝ) := by
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < (1/2:ℝ)^testPower * 10000 by positivity)
    have hmul := mul_le_mul_of_nonneg_right hm hk0.le
    convert hmul using 1
    field_simp
  exact_mod_cast hh

end
end Rigidity
