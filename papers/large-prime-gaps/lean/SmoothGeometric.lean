import SmoothCount

namespace Protected.Moment
open Finset Real
noncomputable section
variable {k p n y : ℕ}

/-- Sum a geometric majorant only up to the actual depth cut-off. -/
lemma series {r : ℝ} (nn : 0 ≤ r) (r1 : r < 1) (n : ℕ) :
    ∑ a ∈ range n, r^(a+1) ≤ r / (1-r) := by
  rw [le_div_iff₀ (by linarith : 0 < 1-r)]
  have eq : (∑ a ∈ range n, r^(a+1)) * (1-r) = r - r^(n+1) := by
    induction n with
    | zero => simp
    | succ m ih =>
      rw [sum_range_succ,add_mul,ih,pow_succ _ (m+1)]
      ring
  rw [eq]
  exact sub_le_self _ (by positivity)

lemma cost_nn (y p k n : ℕ) : 0 ≤ cost (rate y p) k n :=
  sum_nonneg fun _ _ => mul_nonneg (rate_nn ..)
    (sub_nonneg.mpr (pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_right (by norm_num)) _))

lemma series_cost (kp : 0 < k) {A r : ℝ} (na : 0 ≤ A) (nn : 0 ≤ r) (r1 : r < 1)
    (major : ∀ a : ℕ, ((a:ℝ)+1)^k * raw p a ≤ A*r^a) :
    cost (rate y p) k n ≤ 1 + 2 * A * (r/(1-r)) := by
  cases n with
  | zero => simp only [cost,range_zero,sum_empty]; positivity
  | succ n =>
    rw [cost,sum_range_succ']
    have z : rate y p 0 * (((0:ℕ):ℝ) + 1) ^ k - rate y p 0 * ((0:ℕ):ℝ)^k = 1 := by
      simp [rate,zero_pow kp.ne']
    rw [mul_sub (rate _ _ 0),z,add_comm]
    refine add_le_add le_rfl (le_trans ?_
      (mul_le_mul_of_nonneg_left (series nn r1 n) (by positivity : 0 ≤ 2*A)))
    rw [mul_sum]
    refine sum_le_sum fun a _ => ?_
    let b := a+1
    have gt : rate y p b ≤ 2 * raw p b := by
      rw [rate,ite_eq_right (by omega : b ≠ 0)]
      exact mul_le_mul_of_nonneg_right (by split <;> norm_num) (raw_nn ..)
    have w := mul_le_mul_of_nonneg_right gt (by positivity : 0 ≤ ((b:ℝ)+1)^k)
    have u := mul_le_mul_of_nonneg_left
      (sub_le_self (((b:ℝ)+1)^k) (by positivity : 0 ≤ (b:ℝ)^k)) (rate_nn y p b)
    have t := major b
    change rate y p b * (((b:ℝ)+1)^k - b^k) ≤ 2 * A * r^b
    linarith

lemma far (kp : 0 < k) (big : 2 * (2:ℝ)^k ≤ p) :
    cost (rate y p) k n ≤ 1 + 4 * (2:ℝ)^k / p := by
  have pp : (0:ℝ) < p := lt_of_lt_of_le (by positivity) big
  let r := (2:ℝ)^k / p
  have hi : r ≤ 1/2 := by unfold r; rw [div_le_iff₀ pp];linarith
  have nn : 0 ≤ r := by unfold r; positivity
  have aux (a : ℕ) : (a:ℝ)+1 ≤ (2:ℝ)^a := by
    induction a with
    | zero => simp
    | succ a ih => rw [pow_succ,Nat.cast_succ]; linarith
  have cmp (a : ℕ) : ((a:ℝ)+1)^k * raw p a ≤ 1 * r^a := by
    rw [one_mul,raw,show r = 2^k * (p:ℝ)⁻¹ by rw [←div_eq_mul_inv],mul_pow,pow_right_comm]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (aux a) _) (by positivity)
  refine (series_cost kp zero_le_one nn (by linarith) cmp).trans ?_
  have t : r/(1-r) ≤ 2*r := (div_le_iff₀ (by linarith : 0 < 1-r)).mpr (by nlinarith)
  rw [mul_div_assoc]
  change 1 + 2*1*(r/(1-r)) ≤ 1 + 4*r
  linarith

#print axioms far
end
end Protected.Moment
