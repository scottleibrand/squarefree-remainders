import Spectra
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

noncomputable section
open MeasureTheory Set Filter Topology
namespace DeltaLimit

def wave (t : ℝ) : ℂ := Complex.exp (Complex.I * t)
lemma wave_one (t : ℝ) : ‖wave t‖ = 1 := by simp [wave, Complex.norm_exp]
lemma wave_dist (s t : ℝ) : ‖wave s - wave t‖ ≤ min 2 |s-t| := by
  apply le_min
  · exact (norm_sub_le _ _).trans (by rw [wave_one, wave_one]; norm_num)
  rw [show wave s - wave t = wave t * (wave (s-t) - 1) by
    unfold wave; rw [mul_sub, ← Complex.exp_add, Complex.ofReal_sub]; ring_nf]
  rw [norm_mul, wave_one, one_mul, ← Real.norm_eq_abs]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

def phase (y u : ℝ) := wave (2*Real.pi*u*y)
def invert (X : ℝ → ℂ) (y : ℝ) : ℝ := (∫ u, phase y u * X u).re

lemma phaseInt {X : ℝ → ℂ} (hm : Measurable X) (hi : Integrable (fun u => ‖X u‖))
    (y : ℝ) : Integrable (fun u => phase y u * X u) := by
  have hc : Continuous (phase y) := by unfold phase wave; fun_prop
  refine hi.mono' (hc.measurable.mul hm).aestronglyMeasurable ?_
  filter_upwards with u
  rw [norm_mul, phase, wave_one, one_mul]

def osc {w : ℝ} (hw : 0 ≤ w) {l : ℕ → ℝ} (hl : ∀ n, 0 ≤ l n)
    (ht : Tendsto l atTop (𝓝 0)) : Spectra.Modulus where
  o n u := min 2 (|2*Real.pi*u| *(w*l n))
  meas _ := by fun_prop
  nn n _ := le_min (by norm_num) (mul_nonneg (abs_nonneg _) (mul_nonneg hw (hl n)))
  two _ _ := min_le_left _ _
  small u := by
    simpa using (tendsto_const_nhds (x := (2:ℝ))).min
      ((ht.const_mul w).const_mul |2*Real.pi*u|)

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {w : ℝ} {l : ℕ → ℝ}
theorem compareInv (S : Spectra μ) (hw : 0 ≤ w) (hl : ∀ n, 0 ≤ l n)
    (ht : Tendsto l atTop (𝓝 0)) (n : ℕ) :
    ∀ᵐ ω ∂μ, ∀ y t : ℝ, |y-t| ≤ w*l n →
      |invert (fun u => S.X n (ω,u)) y - invert (fun u => S.P (ω,u)) t| ≤
        S.R (osc hw hl ht) n ω := by
  let m := osc hw hl ht
  filter_upwards [(S.bd n).paths S.int, S.limitBand.paths S.int,
    (S.lb m n).paths S.int, (S.rb m n).paths S.int] with ω hx hp ha hb
  intro y t h
  have i := phaseInt (X := fun u => S.X n (ω,u))
    ((S.mx n).comp (measurable_const.prodMk measurable_id)) hx y
  have j := phaseInt (X := fun u => S.P (ω,u))
    (S.mp.comp (measurable_const.prodMk measurable_id)) hp t
  unfold invert
  rw [← Complex.sub_re, ← integral_sub i j]
  refine (Complex.abs_re_le_norm _).trans ((norm_integral_le_integral_norm _).trans ?_)
  change _ ≤ 3 * ((∫ u, S.left m n (ω,u)) + ∫ u, S.right m n (ω,u))
  rw [← integral_add ha hb, ← integral_const_mul]
  refine integral_mono (i.sub j).norm ((ha.add hb).const_mul 3) ?_
  intro u
  have d : ‖phase y u - phase t u‖ ≤ m.o n u := by
    refine (wave_dist _ _).trans (min_le_min le_rfl ?_)
    rw [← mul_sub, abs_mul]
    exact mul_le_mul_of_nonneg_left h (abs_nonneg _)
  refine le_trans ?_ (S.cover m n (ω,u))
  dsimp only
  rw [show phase y u * S.X n (ω,u) - phase t u * S.P (ω,u) =
    phase y u * (S.X n (ω,u) - S.P (ω,u)) + (phase y u - phase t u)*S.P (ω,u) by ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, show ‖phase y u‖ = 1 from wave_one _, one_mul]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right d (norm_nonneg _))

/-- An actual inverse Fourier representation for the smoothed clouds, with
a common target maximum. l is reciprocal log scale. -/
structure Input (μ : Measure Ω) [IsProbabilityMeasure μ] (C : ℕ → Ω → Cloud)
    (H : Ω → ℝ) (l : ℕ → ℝ) (d : ℝ) where
  k : ℝ → ℝ
  noise : Cloud.Noise k
  tail : 1-d ≤ ∫ z in Icc (-d) d, k z
  spec : Spectra μ
  finiteInv : ∀ n, ∀ᵐ ω ∂μ, ∀ y, (C n ω).smooth k y =
    invert (fun u => spec.X n (ω,u)) (y*l n)
  maximum : ∀ᵐ ω ∂μ, IsLUB (insert 0 (range (invert (fun u => spec.P (ω,u))))) (H ω)

theorem spectral_limit {C : ℕ → Ω → Cloud} {H : Ω → ℝ}
    (hw : 0 ≤ w) (hl : ∀ n, 0 < l n) (ht : Tendsto l atTop (𝓝 0))
    (hH : 0 ≤ᵐ[μ] H) (hi : sqInt μ H)
    (hm : ∀ n, sqInt μ (fun ω => (C n ω).peak w))
    (app : ∀ d : ℝ, 0 < d → d < 1 → Nonempty (Input μ C H l d)) :
    Tendsto (fun n => second μ (fun ω => (C n ω).peak w))
      atTop (𝓝 (w^2 * second μ H)) := by
  refine moment_limit hw hH hi hm ?_
  intro d hd h1
  obtain ⟨A⟩ := app d hd h1
  let m := osc hw (fun n => (hl n).le) ht
  refine ⟨⟨A.k, A.noise, A.tail, A.spec.R m, A.spec.ri m, A.spec.decay m, ?_⟩⟩
  intro n
  filter_upwards [compareInv A.spec hw (fun n => (hl n).le) ht n,
    A.finiteInv n, A.maximum] with ω he hf hg
  refine ⟨A.spec.rnn m n ω, ?_, ?_⟩
  · intro y
    rw [hf]
    have hh := (abs_le.mp (he (y*l n) (y*l n) (by simp [mul_nonneg hw (hl n).le]))).2
    exact (sub_le_iff_le_add'.mp hh).trans (add_le_add_left (hg.1 (mem_insert_of_mem _ (mem_range_self _))) _)
  intro c hc
  obtain ⟨v,hv,hcv,_⟩ := hg.exists_between hc
  rcases hv with hv|⟨b,hb⟩
  · refine ⟨0, fun y _ => ?_⟩
    have nn : 0 ≤ (C n ω).smooth A.k y :=
      mul_nonneg (C n ω).hm (Finset.sum_nonneg fun i _ => A.noise.nn _)
    linarith [A.spec.rnn m n ω]
  refine ⟨b/l n, ?_⟩
  intro y hy
  have hn := hl n
  have bound : |y*l n-b| ≤ w*l n := by
    have ha := (div_lt_iff₀ hn).mp hy.1
    have hc := mul_le_mul_of_nonneg_right hy.2 hn.le
    rw [add_mul, div_mul_cancel₀ _ hn.ne'] at hc
    rw [abs_of_pos (sub_pos.mpr ha)]
    linarith
  rw [hf]
  rw [← hb] at hcv
  change c - A.spec.R (osc hw (fun n => (hl n).le) ht) n ω ≤ _
  linarith only [hcv,(abs_le.mp (he (y*l n) b bound)).1]
end DeltaLimit
