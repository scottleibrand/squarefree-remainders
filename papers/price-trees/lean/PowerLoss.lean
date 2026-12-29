import Universal

/-! A tangent inequality converts an average-price guarantee to
a simultaneous bound on the power sum at any specified exponent. -/
namespace Ties
open Real Finset
noncomputable section
variable {p : Word → ℝ} {n : ℕ} {s x y : ℝ}

lemma inverse_tangent (u : 0 < x) (v : 0 < y) (h : 0 < s) :
    (1+s)*x^(-s) - (s/3)*(x^(-s)*(y/x)) ≤ (3:ℝ)^s*y^(-s) := by
  have e : 0 < y/(3*x) := by positivity
  have a : 1 + s - s*(y/(3*x)) ≤ (y/(3*x))^(-s) := by
    rw [rpow_def_of_pos e]
    linarith [add_one_le_exp (log (y/(3*x)) * -s),
      mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos e) h.le]
  apply le_trans (b:=(1 + s - s*(y/(3*x))) * x^(-s)) (by exact le_of_eq (by ring))
  apply (mul_le_mul_of_nonneg_right a (rpow_nonneg u.le _)).trans_eq
  have q := rpow_pos_of_pos u (-s)
  have z : 0 < (3:ℝ)^s := by positivity
  rw [div_rpow v.le (by positivity),mul_rpow (by norm_num : (0:ℝ) ≤ 3) u.le,
    rpow_neg (by norm_num : (0:ℝ) ≤ 3)]
  field_simp

theorem power_transfer (H : Growth p) (X : TopTests p n) (h : 0 < s) :
    ∃ q, Ready q n ∧ (∑ i ∈ level n, (p i)^(-s)) ≤ (3:ℝ)^s * resetMass q n s := by
  obtain ⟨q,B,k⟩ := compare_average H X s
  refine ⟨q,B,?_⟩
  have m := sum_le_sum (s:=level n) (fun i _ =>
    inverse_tangent (H.pos i) (B.G.pos (door++i)) h)
  rw [sum_sub_distrib,←mul_sum,←mul_sum,←mul_sum] at m
  unfold resetMass
  apply le_trans _ m
  linarith [mul_le_mul_of_nonneg_left k h.le]

lemma transfer_enough (u : s ≤ 1) :
    (3:ℝ)^s * (5^s/2) ≤ (8:ℝ)^s := by
  have h := rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤15/8) u
  rw [rpow_one,div_rpow (by norm_num) (by norm_num)] at h
  rw [←mul_div_assoc,←mul_rpow (by norm_num : (0:ℝ)≤3) (by norm_num : (0:ℝ)≤5),
    show (3:ℝ)*5=15 by norm_num]
  have g := (div_le_iff₀ (by positivity : 0 < (8:ℝ)^s)).mp h
  linarith [show 0 < (8:ℝ)^s by positivity]

#print axioms power_transfer
#print axioms transfer_enough
end
end Ties
