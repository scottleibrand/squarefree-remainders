import ShrinkFourier

/-! Remaining arithmetic input in the normalization of the prime model. -/
noncomputable section
open Real Finset DeltaLimit Filter Topology CenterWindow
namespace Shrink

def Arithmetic (γ : ℝ) : Prop :=
  ∃ (Z : ℝ → ℕ → ℕ → ℝ) (g : ℕ → ℝ), Summable g ∧
  ∀ᶠ x in atTop, ∀ i : ℕ, (2:ℝ)^i < (log x)^(1+γ) →
    (∀ n ∈ Icc 1 ⌊x⌋₊, ∀ y, |(2:ℝ)^i * signal n (freq x i) y| ≤ Z x i n) ∧
    (∑ n ∈ Icc 1 ⌊x⌋₊, (tau n)^2 * (Z x i n)^2) ≤ x * (log x)^3 * (g i)^2

theorem of_arithmetic (γ : ℝ) (h : Arithmetic γ) : BandEstimate γ := by
  obtain ⟨Z,g,hg,est⟩ := h
  refine ⟨fun x i n => (tau n * Z x i n)/log x,fun i => |g i|,hg.abs,?_⟩
  filter_upwards [eventually_gt_atTop (1:ℝ),est] with x hx e i hi
  have hl := log_pos hx
  have hp := zero_lt_one.trans hx
  obtain ⟨sup,bd⟩ := e i hi
  constructor
  · intro n hn y
    have ht : 0 ≤ tau n := Nat.cast_nonneg _
    rw [fourier hx i n (mem_Icc.mp hn).1 y,
      show freq x i * tau n * signal n (freq x i) y =
        tau n * (2^i * signal n (freq x i) y) / log x by unfold freq; ring,
      abs_div,abs_of_pos hl,abs_mul,abs_of_nonneg ht]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (sup n hn y) ht) hl.le
  · unfold size
    simp_rw [div_pow,mul_pow,← sum_div]
    apply (div_le_iff₀ (by positivity : 0 < √(x*log x))).mpr
    refine sqrt_le_iff.mpr ⟨by positivity,?_⟩
    rw [mul_pow,sq_abs,sq_sqrt (by positivity),div_le_iff₀ (by positivity : 0 < log x ^ 2)]
    exact bd.trans_eq (by ring)

theorem pilot (h : Arithmetic (1/16)) :
    ∃ c : ℝ, 3 / (π ^ 2 * (3/2 - log 2)) ≤ c ∧ HasConstant c ∧
      Tendsto (fun x => ratio x ((log x)^(-(1/32:ℝ)))) atTop (𝓝 c) := by
  obtain ⟨c,b,f,all⟩ := powers
  exact ⟨c,b,f,all _ (of_arithmetic _ h) (1/32) (by norm_num) (by norm_num)⟩

#print axioms of_arithmetic
#print axioms pilot
end Shrink
