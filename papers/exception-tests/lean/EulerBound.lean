import EulerCert
import EulerMass

/-! Bounding a complete Euler product by a kernel certificate through 8192
and the reciprocal-square integral estimate above it. -/
namespace ShiftGap.Window
open Finset Real
noncomputable section
open scoped Classical

def lowSet := (Ioc 0 8192).filter (fun q => accepted q = true)

theorem low_eq (z : ℕ) : tree z 13 0 = ∏ q ∈ lowSet, (q^2 + z) := by
  rw [tree_eq,show (2:ℕ)^13 = 8192 by decide,lowSet,prod_filter]
  simp only [Nat.zero_add,factor]
  rw [show Ioc 0 8192 = Ico (0+1) (8192+1) by ext i; simp;omega,
    ← prod_Ico_add' _ 0 8192 1,Nat.Ico_zero_eq_range]

theorem tree_pos (z : ℕ) : 0 < tree z 13 0 := by
  rw [low_eq]
  apply prod_pos
  intro p hp
  have := (mem_Ioc.mp (mem_filter.mp hp).1).1
  positivity

theorem ratio (z : ℕ) :
    euler lowSet z = (tree z 13 0:ℝ) / tree 0 13 0 := by
  rw [low_eq,low_eq,Nat.cast_prod,Nat.cast_prod,← prod_div_distrib,euler]
  apply prod_congr rfl
  intro q hq
  have h := (mem_Ioc.mp (mem_filter.mp hq).1).1
  unfold wt
  push_cast
  field_simp
  ring

theorem high_product {S : Finset ℕ} {B : ℕ} (sub : S ⊆ Ioc 8192 B) :
    euler S 320000 ≤ 3^40 := by
  have le : ∑ q ∈ S, wt q ≤ 1/(8192:ℝ) :=
    (sum_le_sum_of_subset_of_nonneg sub (by intros;unfold wt;positivity)).trans
      (by exact_mod_cast tail 8192 B (by decide))
  calc
    _ ≤ ∏ q ∈ S, exp (320000 * wt q) := by
      apply prod_le_prod₀ (fun _ _ => by unfold wt;positivity)
      intro q _
      rw [add_comm];apply add_one_le_exp
    _ = exp (320000 * ∑ q ∈ S, wt q) := by rw [mul_sum,exp_sum]
    _ ≤ exp (40:ℝ) := exp_le_exp.mpr (by linarith)
    _ ≤ _ := by exact_mod_cast WeightedGap.exp_three 40

theorem euler_small {S : Finset ℕ} {B : ℕ} (hS : ∀ q ∈ S, Allowed q ∧ q ≤ B) :
    euler S 320000 ≤ ((tree 320000 13 0:ℝ)/tree 0 13 0) * 3^40 := by
  let A := S.filter (fun q => q ≤ 8192)
  let C := S.filter (fun q => ¬ q ≤ 8192)
  have sub : A ⊆ lowSet := by
    intro q hq
    obtain ⟨h,le⟩ := mem_filter.mp hq
    have ok := (hS q h).1
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨ok.1.pos,le⟩,accepts ok.1 ok.2⟩
  have sub' : C ⊆ Ioc 8192 B := by
    intro q hq
    obtain ⟨h,le⟩ := mem_filter.mp hq
    exact mem_Ioc.mpr ⟨lt_of_not_ge le,(hS q h).2⟩
  have bound : euler A 320000 ≤ euler lowSet 320000 := by
    unfold euler
    rw [← prod_sdiff sub]
    apply le_mul_of_one_le_left (prod_nonneg (by intros;unfold wt;positivity))
    apply one_le_prod₀
    intro q _
    exact le_add_of_nonneg_right (by unfold wt;positivity)
  have eq : euler S 320000 = euler A 320000 * euler C 320000 :=
    (prod_filter_mul_prod_filter_not S (fun q => q ≤ 8192) (fun q => 1+(320000:ℝ)*wt q)).symm
  have rt := ratio 320000
  push_cast at rt
  rw [eq,← rt]
  exact mul_le_mul bound (high_product sub') (prod_nonneg (fun _ _ => by unfold wt;positivity))
    (prod_nonneg (fun _ _ => by unfold wt;positivity))

/-- Uniform bound over every finite set of possible odd prime witnesses. -/
theorem tiny {S : Finset ℕ} {B : ℕ} (hS : ∀ q ∈ S, Allowed q ∧ q ≤ B) :
    ways S 185 ≤ 1 / (10:ℝ)^514 := by
  have h := (euler_bound S 185 (by norm_num : (0:ℝ) ≤ 320000)).trans (euler_small hS)
  have den := tree_pos 0
  have certR :
      ((Nat.factorial 185):ℝ) * tree 320000 13 0 * 3^40 * 10^514 ≤
        (320000:ℝ)^185 * tree 0 13 0 := by exact_mod_cast cert
  have zpos : (0:ℝ) < 320000^185 := pow_pos (by norm_num) _
  have bound : coeff S 185 ≤
      ((tree 320000 13 0:ℝ) / tree 0 13 0 * 3^40) / 320000^185 :=
    (le_div_iff₀' zpos).mpr h
  unfold ways
  apply le_trans (mul_le_mul_of_nonneg_left bound (by positivity))
  rw [div_mul_eq_mul_div,← div_mul_eq_div_div,← mul_div_assoc,
    div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  rw [← mul_assoc,mul_comm (tree 0 13 0:ℝ)]
  exact certR

end
end ShiftGap.Window
