import PowerTranslate

namespace PowerCounts
open Real Spread Representation
open scoped Classical
noncomputable section

lemma length_bound {s : ℝ} (sp : 0 < s) {X : ℕ} (xp : 0 < X) :
    (Nat.log 2 X:ℝ)+1 ≤ (1/(s*Real.log 2)+1)*(X:ℝ)^s := by
  have p : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have q : (Nat.log 2 X:ℝ)*Real.log 2 ≤ Real.log X := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) (by exact_mod_cast Nat.pow_log_le_self 2 xp.ne')
  have x : 0 < (X:ℝ) := by positivity
  have hx := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos x s)
  rw [Real.log_rpow x] at hx
  have t : (Nat.log 2 X:ℝ) ≤ 1/(s*Real.log 2)*(X:ℝ)^s := by
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    linarith only [hx,mul_le_mul_of_nonneg_left q sp.le]
  rw [add_mul,one_mul]
  exact add_le_add t (Real.one_le_rpow (by exact_mod_cast xp) sp.le)

/-- The cost of allowing every prefix length at every input is logarithmic
squared, absorbed in any epsilon of the same exceptional exponent. -/
theorem sparse {P : ℕ → Prop} {δ : ℝ} (hp : negligible P) (dp : 0 < δ) :
    negligible (frequent P δ) := by
  intro ε ep
  obtain ⟨C,cp,est⟩ := hp (ε/2) (by positivity)
  let a := 1/((ε/4)*Real.log 2)+1
  have l : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have ap : 0 < a := by unfold a;positivity
  refine ⟨a^2*C/δ,by positivity,?_⟩
  intro X xp
  have le := length_bound (s:=ε/4) (by positivity) xp
  have n : 0 ≤ size (domain X P)/δ := div_nonneg (size_nonneg _) dp.le
  refine (frequent_bound P dp X).trans ((mul_le_mul
    (pow_le_pow_left₀ (by positivity) le 2)
    (div_le_div_of_nonneg_right (est X xp) dp.le) n (sq_nonneg _)).trans_eq ?_)
  change (a*(X:ℝ)^(ε/4))^2 * (C*(X:ℝ)^((423:ℝ)/709+ε/2)/δ) = _
  have xx : 0 ≤ (X:ℝ) := by positivity
  rw [mul_pow,← Real.rpow_mul_natCast xx,
    show (423:ℝ)/709+ε=ε/4*(↑(2:ℕ):ℝ)+(423/709+ε/2) by push_cast;ring,
    Real.rpow_add (by positivity : 0 < (X:ℝ)) (ε/4*(↑(2:ℕ):ℝ)) (423/709+ε/2)]
  ring

#print axioms sparse
end
end PowerCounts
