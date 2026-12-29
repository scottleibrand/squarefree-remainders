import Four
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt

/-! Elementary logarithmic differentiation of partial sums. -/
open Filter Topology Finset ArithmeticFunction
noncomputable section
namespace PrimeLogs
open DivisorMean

abbrev AF := ArithmeticFunction ℝ
def NN (f : AF) : Prop := ∀ n, 0 ≤ f n
def Mean (f : AF) (d : ℕ) (a : ℝ) : Prop :=
  Tendsto (fun x : ℝ => summ f x / (x*(Real.log x)^d)) atTop (𝓝 a)

def D (f : AF) : AF := ArithmeticFunction.log.pmul f

variable {f g : AF} {a b : ℝ} {d : ℕ}

@[simp] lemma D_apply (f : AF) (n : ℕ) : D f n = Real.log n * f n := rfl

theorem NN.mul (hf : NN f) (hg : NN g) : NN (f*g) := by
  intro n
  rw [mul_apply]
  exact sum_nonneg fun _ _ => mul_nonneg (hf _) (hg _)

theorem NN.der (hf : NN f) : NN (D f) :=
  fun n => mul_nonneg (Real.log_natCast_nonneg n) (hf n)

lemma NN.summ (hf : NN f) (x : ℝ) : 0 ≤ DivisorMean.summ f x :=
  sum_nonneg fun _ _ => hf _

theorem D_mul (f g : AF) : D (f*g) = D f*g + f*D g := by
  ext n
  rw [D_apply, mul_apply, Finset.mul_sum, ArithmeticFunction.add_apply, mul_apply,
      mul_apply, ← sum_add_distrib]
  apply sum_congr rfl
  rintro ⟨r,s⟩ h
  obtain ⟨e,h⟩ := Nat.mem_divisorsAntidiagonal.mp h
  change r*s = n at e
  subst n
  have hr : r ≠ 0 := fun he => h (by simp [he])
  have hs : s ≠ 0 := fun he => h (by simp [he])
  simp only [Nat.cast_mul,Real.log_mul (Nat.cast_ne_zero.mpr hr) (Nat.cast_ne_zero.mpr hs),
    D_apply]
  ring

lemma D_Z : D Z = Λ * Z := by
  rw [vonMangoldt_mul_zeta]
  ext n
  by_cases h : n = 0
  · simp [h]
  rw [D_apply, zon h, mul_one, log_apply]

lemma Mean.dilate (h : Mean f d a) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun x : ℝ => summ f (x/c) / (x*(Real.log x)^d)) atTop (𝓝 (a/c)) := by
  have hlog : Tendsto (fun x : ℝ => Real.log (x/c)/Real.log x) atTop (𝓝 1) := by
    have H := (Real.tendsto_log_atTop.const_div_atTop (Real.log c)).const_sub (1:ℝ)
    rw [sub_zero] at H
    refine H.congr' ?_
    filter_upwards [eventually_gt_atTop (1:ℝ)] with x hx
    have hx' := zero_lt_one.trans hx
    have hl := Real.log_pos hx
    rw [Real.log_div hx'.ne' hc.ne', sub_div, div_self hl.ne']
  have hc' : Tendsto (fun x : ℝ => x/c) atTop atTop := tendsto_id.atTop_div_const hc
  have H := ((Tendsto.comp h hc').div_const c).mul (hlog.pow d)
  rw [one_pow, mul_one] at H
  refine H.congr' ?_
  filter_upwards [eventually_gt_atTop (1:ℝ),hc'.eventually (eventually_gt_atTop 1)] with x hx hx'
  have hl := Real.log_pos hx
  have hl' := Real.log_pos hx'
  have hxp := zero_lt_one.trans hx
  simp only [Function.comp_apply,div_pow]
  field_simp

theorem der_upper (hf : NN f) {x : ℝ} (hx : 1 ≤ x) :
    summ (D f) x ≤ Real.log x * summ f x := by
  unfold summ
  rw [Finset.mul_sum]
  refine sum_le_sum fun n hn => mul_le_mul_of_nonneg_right
    (Real.log_le_log (zero_lt_one.trans_le (div_mem hx hn).1) ?_) (hf n)
  exact (Nat.le_floor_iff (zero_le_one.trans hx)).mp (mem_Icc.mp hn).2

theorem der_lower (hf : NN f) {x c : ℝ} (hc : 1 ≤ c) (hx : c ≤ x) :
    Real.log (x/c) * summ f x ≤ summ (D f) x + Real.log x * summ f (x/c) := by
  have hx0 := zero_le_one.trans (hc.trans hx)
  have hc0 := zero_lt_one.trans_le hc
  have hle := div_le_self hx0 hc
  have hS : (Icc 1 ⌊x⌋₊).filter (fun n => n ≤ ⌊x/c⌋₊) = Icc 1 ⌊x/c⌋₊ := by
    ext n
    simp only [mem_filter,mem_Icc]
    have := Nat.floor_mono hle
    omega
  unfold summ
  rw [← hS, sum_filter, Finset.mul_sum, Finset.mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun n hn => ?_
  by_cases h : n ≤ ⌊x/c⌋₊
  · rw [ite_eq_left h]
    exact le_add_of_nonneg_of_le (hf.der n) (mul_le_mul_of_nonneg_right
      (Real.log_le_log (div_pos (hc0.trans_le hx) hc0) hle) (hf n))
  rw [ite_eq_right h, mul_zero, add_zero]
  exact mul_le_mul_of_nonneg_right (Real.log_le_log (div_pos (hc0.trans_le hx) hc0)
    ((Nat.floor_lt (by positivity)).mp (lt_of_not_ge h)).le) (hf n)

theorem Mean.der (h : Mean f d a) (hf : NN f) : Mean (D f) (d+1) a := by
  unfold Mean at h ⊢
  refine tendsto_order.mpr ⟨fun b hb => ?_,fun b hb => ?_⟩
  · have H := (tendsto_id (α := ℝ) (x := atTop)).const_div_atTop a
    have he := H.const_sub a
    rw [sub_zero] at he
    obtain ⟨c,hc,hb'⟩ := ((eventually_ge_atTop (1:ℝ)).and
      (he.eventually_const_lt hb)).exists
    have hc0 := zero_lt_one.trans_le hc
    have t := (h.mul ((Real.tendsto_log_atTop.const_div_atTop (Real.log c)).const_sub (1:ℝ))).sub
      (Mean.dilate h hc0)
    rw [sub_zero,mul_one] at t
    filter_upwards [eventually_gt_atTop c, t.eventually_const_lt hb'] with x hx hi
    apply hi.trans_le
    have hl := Real.log_pos (hc.trans_lt hx)
    have hx0 := hc0.trans hx
    have H := der_lower hf hc hx.le
    rw [Real.log_div hx0.ne' hc0.ne'] at H
    rw [pow_succ]
    field_simp
    linarith
  filter_upwards [eventually_gt_atTop (1:ℝ), h.eventually_lt_const hb] with x hx hi
  apply lt_of_le_of_lt _ hi
  have hx0 := zero_lt_one.trans hx
  have hl := Real.log_pos hx
  rw [pow_succ]
  field_simp
  exact der_upper hf hx.le

#print axioms D_mul
#print axioms D_Z
#print axioms Mean.der

end PrimeLogs
