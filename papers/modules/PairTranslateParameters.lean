import PairBoxStatement

/-! Choose Z as the ceiling of X^(1/5) and Q as the quotient U/Z.
The strict gap comes from 7/12 - 11/20 = 1/30. -/
namespace PairEnergy
open Real
noncomputable section
variable {Q V Z X U : ℕ} {β : ℝ}

lemma whole (xp : (0:ℝ) < X) (cut : (X:ℝ)^(1/5:ℝ) ≤ Z) (budget : Q*Z ≤ U) :
    X/U^2*Q^2 ≤ Z^3 := by
  have zp : (0:ℝ) < Z := lt_of_lt_of_le (by positivity) cut
  have zp' : 0 < Z := by exact_mod_cast zp
  have h : X ≤ Z^5 := by
    have aux := pow_le_pow_left₀ (by positivity) cut 5
    rw [← rpow_mul_natCast xp.le,show (1:ℝ)/5*(5:ℕ) = 1 by norm_num,rpow_one] at aux
    exact_mod_cast aux
  apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < Z^2)
  rw [mul_assoc,← mul_pow, ← pow_add]
  exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left budget 2)).trans
    ((Nat.div_mul_le_self _ _).trans h)

lemma gap_size {x u v z q : ℝ} (xs : 1 ≤ x) (big : 64 ≤ x^(1/30:ℝ))
    (qp : 0 ≤ q) (cut : x^(1/5:ℝ) ≤ z) (budget : q*z ≤ u)
    (top : u ≤ x^(3/8:ℝ)) (lo : x^(7/24:ℝ) < v) : 8*q^2*(4*z) < v^2 := by
  have xp : 0 < x := by linarith
  have zp : 0 < z := lt_of_lt_of_le (by positivity) cut
  apply lt_of_mul_lt_mul_right _ zp.le
  calc
    8*q^2*(4*z)*z = 32*(q*z)^2 := by ring
    _ ≤ x^(1/30:ℝ)*(x^(3/8:ℝ))^2 :=
      mul_le_mul (by linarith) (pow_le_pow_left₀ (by positivity) (budget.trans top) 2)
        (by positivity) (by positivity)
    _ = (x^(7/24:ℝ))^2*x^(1/5:ℝ) := by
      rw [← rpow_mul_natCast xp.le,← rpow_mul_natCast xp.le,← rpow_add xp,← rpow_add xp]
      norm_num
    _ < _ := (mul_lt_mul_of_pos_right (show (x^(7/24:ℝ))^2 < v^2 by gcongr)
         (show 0 < x^(1/5:ℝ) by positivity)).trans_le (mul_le_mul_of_nonneg_left cut (by positivity))

lemma parameters (xs : (1:ℝ) ≤ X) (vp : 0 < V) (uv : V ≤ U) (b : 5/8 ≤ β)
    (big : 64 ≤ (X:ℝ)^(1/30:ℝ)) (top : (U:ℝ) ≤ (X:ℝ)^(1-β))
    (lo : (X:ℝ)^(7/24:ℝ) < V) :
    ∃ Q Z : ℕ, (Z:ℝ) ≤ 2*(X:ℝ)^(1/5:ℝ) ∧ 4 ≤ V ∧ 0 < Q ∧ 0 < Z ∧ 8*Z ≤ V ∧
      8*Q^2*(4*Z) < V^2 ∧ 2*Q ≤ V ∧ 2*U ≤ Q*(4*Z) ∧ X/U^2*Q^2 ≤ Z^3 := by
  have xp : (0:ℝ) < X := by linarith
  let Z := ⌈(X:ℝ)^(1/5:ℝ)⌉₊
  let Q := U/Z
  have cut : (X:ℝ)^(1/5:ℝ) ≤ Z := Nat.le_ceil _
  have zp : 0 < Z := by exact_mod_cast (lt_of_lt_of_le (by positivity) cut : (0:ℝ) < Z)
  have maxZ : (Z:ℝ) ≤ 2*(X:ℝ)^(1/5:ℝ) := by
    have one := one_le_rpow xs (show (0:ℝ) ≤ 1/5 by norm_num)
    have a : (Z:ℝ) < (X:ℝ)^(1/5:ℝ)+1 := Nat.ceil_lt_add_one (by positivity)
    linarith
  have short : 8*Z ≤ V := by
    have high := big.trans (rpow_le_rpow_of_exponent_le xs (show (1:ℝ)/30 ≤ 11/120 by norm_num))
    have aux : 8*(Z:ℝ) ≤ (V:ℝ) := by
      calc
        _ ≤ 16*(X:ℝ)^(1/5:ℝ) := by linarith
        _ ≤ (X:ℝ)^(11/120:ℝ)*(X:ℝ)^(1/5:ℝ) := by gcongr;linarith
        _ = (X:ℝ)^(7/24:ℝ) := by rw [← rpow_add xp];norm_num
        _ ≤ _ := lo.le
    exact_mod_cast aux
  have qp : 0 < Q := Nat.div_pos (by omega) zp
  have budget : Q*Z ≤ U := Nat.div_mul_le_self _ _
  have gap : 8*Q^2*(4*Z) < V^2 := by
    have up := top.trans (rpow_le_rpow_of_exponent_le xs (show 1-β ≤ 3/8 by linarith))
    exact_mod_cast gap_size xs big (by positivity : (0:ℝ) ≤ Q) cut (by exact_mod_cast budget) up lo
  have tiny : 2*Q ≤ V := by
    by_contra! e
    have gt := Nat.pow_le_pow_left e.le 2
    have cap : (2*Q)^2 ≤ 8*Q^2*(4*Z) := by
      rw [mul_pow]
      exact (Nat.mul_le_mul_right _ (show 2^2 ≤ 8 by norm_num)).trans
        (Nat.le_mul_of_pos_right _ (by positivity))
    exact gap.not_ge (gt.trans cap)
  have fits : 2*U ≤ Q*(4*Z) := by
    have h : U < Q*Z+Z := Nat.lt_div_mul_add zp
    have zle := Nat.le_mul_of_pos_left Z qp
    rw [show Q*(4*Z) = 4*(Q*Z) by ring]
    omega
  exact ⟨Q,Z,maxZ,by omega,qp,zp,short,gap,tiny,fits,whole xp cut budget⟩

#print axioms parameters
end
end PairEnergy
