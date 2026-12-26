import PairSieveDimensions

/-! Scale inequalities for the diagonal and the two terms in
the off-diagonal estimate, prior to summing over h. -/
namespace PairSieve
open Real
noncomputable section

variable {R M D p q : ℝ} {V J h : ℕ}

theorem Dimensions.ge (s : Dimensions R V J) : 1 ≤ R := le_trans (by norm_num) s.big
theorem Dimensions.pos (s : Dimensions R V J) : 0 < R := lt_of_lt_of_le zero_lt_one s.ge

theorem Dimensions.diagonal (s : Dimensions R V J) (hp : 0 < h) (hj : h ≤ J)
    (mp : 0 < M) (many : R^2 ≤ M*D) :
    (4*V:ℝ)*(2*J/(h:ℝ)+1)/M ≤ 12*D*(R^25/h) := by
  have rp := s.pos
  have one : (1:ℝ) ≤ J/(h:ℝ) := (one_le_div (by positivity)).mpr (by exact_mod_cast hj)
  calc
    _ ≤ (4*V:ℝ)*(2*J/(h:ℝ)+J/(h:ℝ))/M :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add le_rfl one)
        (by positivity)) mp.le
    _ = 12*((V:ℝ)*J)/(M*h) := by ring
    _ ≤ 12*R^27/(M*h) := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left s.area (by norm_num)) (by positivity)
    _ ≤ 12*D*(R^25/h) := by
      field_simp
      exact many

theorem Dimensions.zero_cost (s : Dimensions R V J) (hp : 0 < h)
    (pl : R^2 ≤ p) (ql : R^2 ≤ q) :
    (4*V:ℝ)*(2*J)/((h:ℝ)*p*q) ≤ 8*(R^25/h) := by
  have rp := s.pos
  have pp : 0 < p := lt_of_lt_of_le (by positivity) pl
  have qp : 0 < q := lt_of_lt_of_le (by positivity) ql
  have one := one_le_pow₀ s.ge (n:=2)
  have low : R^2 ≤ p*q := by
    exact pl.trans (le_mul_of_one_le_right pp.le (one.trans ql))
  calc
    _ = 8*((V:ℝ)*J)/((h:ℝ)*(p*q)) := by ring
    _ ≤ 8*R^27/((h:ℝ)*(p*q)) := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left s.area (by norm_num)) (by positivity)
    _ ≤ 8*R^27/((h:ℝ)*R^2) := div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul_of_nonneg_left low (by positivity))
    _ = _ := by field_simp

theorem Dimensions.other_cost (s : Dimensions R V J) (hj : h ≤ J)
    (pp : 0 ≤ p) (qp : 0 ≤ q) (pl : p ≤ 16*R^2) (ql : q ≤ 16*R^2) :
    (h:ℝ)*p*q+4*V+2*J ≤ 262*R^18 := by
  have rp := s.pos
  have low : (h:ℝ) ≤ R^14 := (Nat.cast_le.mpr hj).trans s.high
  have hi := mul_le_mul (mul_le_mul low pl pp (by positivity)) ql qp (by positivity)
  have bw : (V:ℝ) ≤ R^18 := s.width.trans (pow_le_pow_right₀ s.ge (by decide))
  have bh : (J:ℝ) ≤ R^18 := s.high.trans (pow_le_pow_right₀ s.ge (by decide))
  linarith only [hi,bw,bh]

end
end PairSieve
