import LogSum

open Filter Topology MeasureTheory Finset ArithmeticFunction
open scoped ArithmeticFunction.zeta
noncomputable section
namespace DivisorMean

def Good (f : ArithmeticFunction ℝ) (k : ℕ) (a C : ℝ) : Prop :=
  ∀ x : ℝ, 1 ≤ x →
    |summ f x - a*x*(Real.log x)^(k+1)| ≤ C*x*(1+Real.log x)^k

lemma div_mem {x : ℝ} (hx : 1 ≤ x) {n : ℕ} (hn : n ∈ Icc 1 ⌊x⌋₊) :
    1 ≤ (n:ℝ) ∧ 1 ≤ x/n ∧ x/n ≤ x := by
  obtain ⟨l,r⟩ := mem_Icc.mp hn
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast l
  have xn := (zero_lt_one.trans_le hx).le
  exact ⟨hn',(one_le_div (zero_lt_one.trans_le hn')).mpr ((Nat.le_floor_iff xn).mp r),
    div_le_self xn hn'⟩

lemma harmonic {x : ℝ} (hx : 1 ≤ x) :
    |(∑ n ∈ Icc 1 ⌊x⌋₊, 1/(n:ℝ)) - Real.log x| ≤ 1 := by
  simpa [term] using log_sum 0 hx

theorem two : Good (Z*Z) 0 1 2 := by
  intro x hx
  have hx' := (zero_lt_one.trans_le hx).le
  let s := Icc 1 ⌊x⌋₊
  have h : |summ (Z*Z) x - ∑ n ∈ s, x/n| ≤ x := by
    rw [summ_z_mul _ hx']
    simp_rw [summ_z]
    rw [← sum_sub_distrib]
    apply (abs_sum_le_sum_abs _ _).trans
    refine (sum_le_sum (g := fun _ => (1:ℝ)) ?_).trans ?_
    · intro n hn
      have t := (div_mem hx hn).2.1
      exact abs_le.mpr ⟨by linarith [Nat.lt_floor_add_one (x/n)],
        by linarith [Nat.floor_le (zero_le_one.trans t)]⟩
    simp [Nat.card_Icc, Nat.floor_le hx']
  have h' := mul_le_mul_of_nonneg_left (harmonic hx) hx'
  rw [show x * |(∑ n ∈ Icc 1 ⌊x⌋₊, 1/(n:ℝ)) - Real.log x| =
      |x*((∑ n ∈ Icc 1 ⌊x⌋₊, 1/(n:ℝ)) - Real.log x)| by rw [abs_mul, abs_of_nonneg hx'],
      mul_sub, Finset.mul_sum] at h'
  simp only [mul_one_div,mul_one] at h'
  simp only [pow_zero, Nat.zero_add,pow_one,one_mul,mul_one]
  exact (abs_sub_le _ (∑ n ∈ s, x/n) _).trans (by rw [two_mul]; exact add_le_add h h')

lemma main_term (k : ℕ) {x a : ℝ} (hx : 1 ≤ x) (ha : 0 ≤ a) :
    |(∑ n ∈ Icc 1 ⌊x⌋₊, a*(x/n)*(Real.log (x/n))^k)
      - a/(k+1:ℝ) * x * (Real.log x)^(k+1)| ≤ a*x*(1+Real.log x)^k := by
  have hx' := zero_lt_one.trans_le hx
  have hl := Real.log_nonneg hx
  have eq : (∑ n ∈ Icc 1 ⌊x⌋₊, a*(x/n)*(Real.log (x/n))^k) =
      a*x*(∑ n ∈ Icc 1 ⌊x⌋₊, term k x n) := by
    rw [Finset.mul_sum]
    apply sum_congr rfl
    intro n hn
    have hn' := zero_lt_one.trans_le (div_mem hx hn).1
    rw [term,Real.log_div hx'.ne' hn'.ne']
    ring
  rw [eq, show a/(k+1:ℝ) * x * (Real.log x)^(k+1) =
    a*x*((Real.log x)^(k+1)/(k+1:ℝ)) by ring, ← mul_sub,abs_mul,
    abs_of_nonneg (mul_nonneg ha hx'.le)]
  exact mul_le_mul_of_nonneg_left ((log_sum k hx).trans
    (pow_le_pow_left₀ hl (le_add_of_nonneg_left zero_le_one) _)) (by positivity)

lemma error_sum (k : ℕ) {x C : ℝ} (hx : 1 ≤ x) (hC : 0 ≤ C) :
    (∑ n ∈ Icc 1 ⌊x⌋₊, C*(x/n)*(1+Real.log (x/n))^k) ≤
      C*x*(1+Real.log x)^(k+1) := by
  have hx' := zero_lt_one.trans_le hx
  have hl := Real.log_nonneg hx
  calc
    _ ≤ ∑ n ∈ Icc 1 ⌊x⌋₊, C*x*(1+Real.log x)^k*(1/n) := by
      apply sum_le_sum
      intro n hn
      obtain ⟨_,h1,h2⟩ := div_mem hx hn
      apply le_trans (b := C*(x/n)*(1+Real.log x)^k)
      · apply mul_le_mul_of_nonneg_left _ (by positivity)
        have hl' := Real.log_nonneg h1
        exact pow_le_pow_left₀ (by positivity)
          (by linarith [Real.log_le_log (zero_lt_one.trans_le h1) h2]) _
      · exact le_of_eq (by ring)
    _ ≤ _ := by
      rw [← Finset.mul_sum, pow_succ, ← mul_assoc]
      exact mul_le_mul_of_nonneg_left (by linarith [(abs_le.mp (harmonic hx)).2]) (by positivity)

theorem Good.next {k : ℕ} {a C : ℝ} {f : ArithmeticFunction ℝ}
    (h : Good f k a C) (ha : 0 ≤ a) (hC : 0 ≤ C) :
    Good (Z*f) (k+1) (a/(↑(k+1)+1:ℝ)) (C+a) := by
  intro x hx
  rw [summ_z_mul _ (zero_le_one.trans hx), add_mul,add_mul]
  refine (abs_sub_le _ _ _).trans (add_le_add ?_ (main_term (k+1) hx ha))
  rw [← sum_sub_distrib]
  exact (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun n hn =>
    h _ (div_mem hx hn).2.1).trans (error_sum k hx hC))

def four := Z*(Z*(Z*Z))

theorem four_error : Good four 2 (1/6) (7/2) := by
  have h := (two.next (by norm_num) (by norm_num)).next (by norm_num) (by norm_num)
  convert h using 1 <;> norm_num [four]

theorem four_limit :
    Tendsto (fun x : ℝ => summ four x / (x*(Real.log x)^3)) atTop (𝓝 (1/6)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have t := Real.tendsto_log_atTop.inv_tendsto_atTop.const_mul (14:ℝ)
  rw [mul_zero] at t
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds t
    (Eventually.of_forall fun _ => norm_nonneg _) ?_
  filter_upwards [eventually_gt_atTop (1:ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1:ℝ))] with x hx hl
  have hx' := zero_lt_one.trans hx
  have hl' := zero_lt_one.trans_le hl
  have e := four_error _ hx.le
  rw [Real.norm_eq_abs,div_sub' (by positivity), abs_div,
    abs_of_pos (by positivity : 0 < x*(Real.log x)^3)]
  rw [show (x * Real.log x ^ 3) * ((1:ℝ)/6) = 1/6 * x * Real.log x ^ 3 by ring]
  apply (div_le_div_of_nonneg_right e (by positivity)).trans
  rw [Pi.inv_apply]
  field_simp
  nlinarith [sq_nonneg (Real.log x-1)]

end DivisorMean
