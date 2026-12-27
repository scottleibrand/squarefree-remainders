import SmoothGeometric

namespace Protected.Moment
open Finset Real
noncomputable section
variable {k p n y : ℕ}

lemma half : exp (1/4) ≤ (4:ℝ)/3 := by
  have t := Real.add_one_le_exp (-(1/4))
  rw [exp_neg,←one_div,le_div_iff₀ (exp_pos _)] at t
  linarith

lemma am (kp : 0 < k) (a : ℕ) :
    ((a:ℝ)+1)^k ≤ (4*(k:ℝ))^k * exp (1/4)^a := by
  have k1 : 1 ≤ (k:ℝ) := by exact_mod_cast kp
  have g : (0:ℝ) < k := by positivity
  have t : ((a:ℝ)+1) / (4*k) ≤ exp ((a:ℝ)/(4*k)) := by
    refine le_trans ?_ (Real.add_one_le_exp _)
    rw [add_div]
    exact add_le_add le_rfl (by rw [div_le_iff₀ (by positivity : 0 < 4*(k:ℝ))];linarith)
  rw [div_le_iff₀ (by positivity : 0 < 4*(k:ℝ)),mul_comm] at t
  have h := pow_le_pow_left₀ (by positivity) t k
  rw [mul_pow,←exp_nat_mul,show (k:ℝ)*(a/(4*k)) = (a:ℝ)*(1/4) by field_simp,exp_nat_mul] at h
  exact h

lemma near (kp : 0 < k) (hp : p.Prime) :
    cost (rate y p) k n ≤ exp (5 + 4*(k:ℝ)^2) := by
  let A := (4*(k:ℝ))^k
  have k1 : (1:ℝ) ≤ k := Nat.one_le_cast.mpr kp
  have one : 1 ≤ A := one_le_pow₀ (by linarith : (1:ℝ) ≤ 4*k)
  have p2 : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have pp : (0:ℝ) < p := by linarith
  have r : exp (1/4)*(p:ℝ)⁻¹ ≤ 2/3 := by
    rw [←div_eq_mul_inv,div_le_iff₀ pp]
    linarith [half]
  have cmp (a : ℕ) : ((a:ℝ)+1)^k * raw p a ≤ A * (2/3)^a := by
    refine (mul_le_mul_of_nonneg_right (am kp a) (raw_nn p a)).trans ?_
    rw [raw,mul_assoc,←mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) r a)
      (by positivity)
  refine (series_cost kp (zero_le_one.trans one) (by norm_num) (by norm_num) cmp).trans ?_
  have ex : A ≤ exp (4*(k:ℝ)^2) := by
    rw [show 4*(k:ℝ)^2 = (k:ℝ)*(4*k) by ring,exp_nat_mul]
    exact pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (4*k)]) k
  rw [exp_add]
  exact (show 1+2*A*(2/3/(1-2/3)) ≤ 5*A by linarith).trans
    (mul_le_mul (by linarith [Real.add_one_le_exp 5]) ex (by linarith) (exp_pos _).le)

theorem local_exp (kp : 0 < k) (hp : p.Prime) :
    cost (rate y p) k n ≤ exp (
      (if p < 2*2^k then 5 + 4*(k:ℝ)^2 else 0) + 4 * (2:ℝ)^k / p) := by
  split
  · exact (near kp hp).trans (exp_le_exp.mpr (le_add_of_nonneg_right (by positivity)))
  next h =>
    have t : 2 * (2:ℝ)^k ≤ p := by exact_mod_cast le_of_not_gt h
    rw [zero_add]
    exact (far kp t).trans (by rw [add_comm]; exact Real.add_one_le_exp _)

#print axioms local_exp
end
end Protected.Moment
