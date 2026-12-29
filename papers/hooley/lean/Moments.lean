import Windows

noncomputable section
open MeasureTheory Set Filter Topology
namespace DeltaLimit
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

def second (μ : Measure Ω) (X : Ω → ℝ) := ∫ ω, X ω ^ 2 ∂μ
def sqInt (μ : Measure Ω) (X : Ω → ℝ) := Integrable (fun ω => X ω ^ 2) μ

theorem young {X Y Z : Ω → ℝ} {a b d : ℝ} (hd : 0 < d)
    (hx : sqInt μ X) (hy : sqInt μ Y) (hz : sqInt μ Z)
    (h : ∀ᵐ ω ∂μ, 0 ≤ X ω ∧ X ω ≤ a*Y ω + b*Z ω) :
    second μ X ≤ (1+d)*a^2 * second μ Y + ((1+d)/d)*b^2 * second μ Z := by
  unfold second
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add (hy.const_mul _) (hz.const_mul _)]
  refine integral_mono_ae hx ((hy.const_mul _).add (hz.const_mul _)) ?_
  filter_upwards [h] with ω hω
  refine (pow_le_pow_left₀ hω.1 hω.2 2).trans ?_
  field_simp
  nlinarith only [sq_nonneg (d*a*Y ω - b*Z ω)]

/-- One kernel per tolerance. No uniformity in its bandwidth is needed. -/
structure Approx (μ : Measure Ω) (C : ℕ → Ω → Cloud) (H : Ω → ℝ) (w d : ℝ) where
  k : ℝ → ℝ
  noise : Cloud.Noise k
  tail : 1-d ≤ ∫ z in Icc (-d) d, k z
  R : ℕ → Ω → ℝ
  int : ∀ n, sqInt μ (R n)
  vanishes : Tendsto (fun n => second μ (R n)) atTop (𝓝 0)
  controls : ∀ n, ∀ᵐ ω ∂μ, 0 ≤ R n ω ∧
    (∀ y, (C n ω).smooth k y ≤ H ω + R n ω) ∧
    ∀ b < H ω, ∃ a, ∀ y ∈ Ioc a (a+w), b - R n ω ≤ (C n ω).smooth k y

def factor (w d : ℝ) := (w+2*d)/(1-d)

theorem moment_limit {C : ℕ → Ω → Cloud} {H : Ω → ℝ} {w : ℝ}
    (hw : 0 ≤ w) (hH : 0 ≤ᵐ[μ] H) (hi : sqInt μ H)
    (hm : ∀ n, sqInt μ (fun ω => (C n ω).peak w))
    (app : ∀ d : ℝ, 0 < d → d < 1 → Nonempty (Approx μ C H w d)) :
    Tendsto (fun n => second μ (fun ω => (C n ω).peak w))
      atTop (𝓝 (w^2 * second μ H)) := by
  let M := fun n ω => (C n ω).peak w
  have splitBound (d : ℝ) (hd : 0 < d) (hd' : d < 1) (A : Approx μ C H w d) (n : ℕ) :
      ∀ᵐ ω ∂μ, w*H ω ≤ M n ω + w*A.R n ω ∧
        M n ω ≤ factor w d * (H ω + A.R n ω) := by
    filter_upwards [A.controls n, hH] with ω hh hω
    obtain ⟨hr, hu, hl⟩ := hh
    have down (b : ℝ) (hb : b < H ω) : w*b ≤ M n ω + w*A.R n ω := by
      obtain ⟨a,ha⟩ := hl b hb
      have h := (Cloud.len a w (b-A.R n ω) hw).ge.trans
        ((setIntegral_mono_on (integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top))
        ((C n ω).smooth_int A.noise).integrableOn measurableSet_Ioc ha).trans
          ((C n ω).lower A.noise a w))
      unfold M
      linarith
    constructor
    · by_contra! bad
      have hw' : 0 < w := hw.lt_of_ne (by
        intro hz
        have nn : 0 ≤ M n ω := (C n ω).peak_nn _
        nlinarith only [bad,nn,congrArg (· * A.R n ω) hz,congrArg (· * H ω) hz])
      obtain ⟨b,hb,hb'⟩ := exists_between ((div_lt_iff₀' hw').mpr bad)
      exact (down b hb').not_gt ((div_lt_iff₀' hw').mp hb)
    · exact (C n ω).top_bound hw hd.le hd' A.noise A.tail hω hr hu
  have h0 : Tendsto (fun d : ℝ => d) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have small : ∀ᶠ d : ℝ in 𝓝[>] 0, 0 < d ∧ d < 1 :=
    Eventually.and (show ∀ᶠ d : ℝ in 𝓝[>] 0, 0 < d from self_mem_nhdsWithin)
      (h0.eventually_lt_const zero_lt_one)
  apply tendsto_order.mpr
  constructor
  · intro b hb
    have h1 : Tendsto (fun d : ℝ => (1+d)*b) (𝓝[>] 0) (𝓝 b) := by
      simpa using (h0.const_add 1).mul_const b
    obtain ⟨d, ⟨hd,hd'⟩, hb'⟩ := (small.and (h1.eventually_lt_const hb)).exists
    obtain ⟨A⟩ := app d hd hd'
    have h2 := (A.vanishes.const_mul ((1+d)/d*w^2)).const_add ((1+d)*b)
    rw [mul_zero, add_zero] at h2
    filter_upwards [h2.eventually_lt_const hb'] with n hn
    have h3 := young (a := 1/w) (b := 1) hd hi (hm n) (A.int n)
    by_cases hw0 : w = 0
    · rw [hw0, zero_pow (by decide : 2 ≠ 0), zero_mul] at hb
      exact hb.trans_le (integral_nonneg fun _ => sq_nonneg _)
    have hw' := lt_of_le_of_ne hw (Ne.symm hw0)
    have h4 := h3 (by
      filter_upwards [hH, splitBound d hd hd' A n] with ω hω hs
      refine ⟨hω, ?_⟩
      rw [one_mul, div_mul_eq_mul_div, one_mul, ← sub_le_iff_le_add, le_div_iff₀ hw']
      linarith [show w*H ω ≤ (C n ω).peak w + w*A.R n ω from hs.1])
    have h5 := mul_le_mul_of_nonneg_left h4 (sq_nonneg w)
    rw [mul_add, ← mul_assoc, show w^2*((1+d)*(1/w)^2) = 1+d by field_simp,
      show w^2*((1+d)/d*1^2*second μ (A.R n)) = ((1+d)/d*w^2)*second μ (A.R n) by ring] at h5
    exact lt_of_mul_lt_mul_left (lt_of_add_lt_add_right (hn.trans_le h5)) (by positivity)
  · intro b hb
    have h0 : Tendsto (fun d : ℝ => d) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    have h1 : Tendsto (fun d : ℝ => (1+d)*(factor w d)^2*second μ H)
        (𝓝[>] 0) (𝓝 (w^2 * second μ H)) := by
      have hf : Tendsto (fun d => factor w d) (𝓝[>] 0) (𝓝 w) := by
        simpa [factor, Pi.div_def] using
          ((h0.const_mul 2).const_add w).div (h0.const_sub 1) (by norm_num)
      simpa using ((h0.const_add 1).mul (hf.pow 2)).mul_const (second μ H)
    obtain ⟨d, ⟨hd,hd'⟩, hb'⟩ := (small.and (h1.eventually_lt_const hb)).exists
    obtain ⟨A⟩ := app d hd hd'
    have h2 := (A.vanishes.const_mul ((1+d)/d*(factor w d)^2)).const_add
      ((1+d)*(factor w d)^2*second μ H)
    rw [mul_zero, add_zero] at h2
    filter_upwards [h2.eventually_lt_const hb'] with n hn
    refine lt_of_le_of_lt (young hd (hm n) hi (A.int n) ?_) hn
    filter_upwards [splitBound d hd hd' A n] with ω hs
    exact ⟨(C n ω).peak_nn w, by rw [← mul_add]; exact hs.2⟩
end DeltaLimit
