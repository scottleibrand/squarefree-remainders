import AiryGrid
import AiryUpper

/-! Convert pointwise dilation and tail control into uniform bounds on the
test used in a positive backward product. -/
noncomputable section
open Real Set MeasureTheory
open scoped RealInnerProductSpace
namespace AiryODE
variable {ρ : Measure ℝ}
abbrev Space (ρ : Measure ℝ) := Lp ℝ 2 ρ

def Nonneg (v : Space ρ) := ∀ᵐ x ∂ρ, 0 ≤ v x
def pair (f : ℝ → ℝ) (v : Space ρ) := ∫ x, f x * v x ∂ρ
def projection (h r : ℝ) (v : Space ρ) := pair (test h r) v

theorem inner_pair {f : ℝ → ℝ} (hf : MemLp f 2 ρ) (v : Space ρ) :
    ⟪hf.toLp f,v⟫ = pair f v := by
  rw [L2.inner_def,pair]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with x hx
  rw [hx,Real.inner_apply,mul_comm]

theorem square_pair {f : ℝ → ℝ} (hf : MemLp f 2 ρ) :
    ‖hf.toLp f‖^2 = ∫ x, f x^2 ∂ρ := by
  rw [NoGap.normIntegral]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with x hx
  rw [hx]

theorem pair_bound {f : ℝ → ℝ} (hf : MemLp f 2 ρ) (v : Space ρ) :
    pair f v ≤ ‖hf.toLp f‖ * ‖v‖ := by
  rw [← inner_pair hf]
  exact real_inner_le_norm _ _

def price (l : ℝ) := √(1+(2*l)⁻¹)

theorem env_norm (g : Grid ρ) {h l : ℝ} (hl : 0 < l) (hh : 0 < h) (hu : h ≤ 1) :
    ‖(env_mem g hl hh hu).toLp (env h l)‖ ≤ price l := by
  unfold price
  apply le_of_sq_le_sq _ (sqrt_nonneg _)
  rw [square_pair,sq_sqrt (by positivity)]
  exact (env_sq g hl hh hu).2

theorem env_pair (g : Grid ρ) {h l : ℝ} (hl : 0 < l) (hh : 0 < h) (hu : h ≤ 1)
    (v : Space ρ) : pair (env h l) v ≤ price l * ‖v‖ :=
  (pair_bound (env_mem g hl hh hu) v).trans
    (mul_le_mul_of_nonneg_right (env_norm g hl hh hu) (norm_nonneg _))

def weighted (h l r x : ℝ) := exp (weightFn h l x) * test h r x

structure Dom (l D : ℝ) : Prop where
  pos : 0 < D
  control : ∀ h > 0, ∀ r ≥ l, ∀ x, weighted h l r x ≤ D * env h l x

theorem domination {l : ℝ} (hl : 0 < l) : ∃ D, Dom l D := by
  obtain ⟨D,hd,d⟩ := uniform_envelope hl l hl.le
  refine ⟨D,hd,fun h hh r hr x => ?_⟩
  rcases le_or_gt 0 x with hx|hx
  · unfold weighted test env
    rw [cut_right hx,cut_right hx]
    have j := (mul_le_mul_of_nonneg_left (F_jets (r*(h*x)))
      (exp_pos (weight l (h*x))).le).trans (d r hr _ (mul_nonneg hh.le hx))
    unfold weightFn shape envelopeFn
    rw [neg_mul l] at j
    linarith only [mul_le_mul_of_nonneg_left j (sqrt_nonneg h)]
  · simp [weighted,test,env,hx]

variable {h l r D : ℝ}

theorem Dom.plain (d : Dom l D) (hl : 0 < l) (hh : 0 < h) (hr : l ≤ r) (x : ℝ) :
    test h r x ≤ D * env h l x := by
  refine le_trans ?_ (d.control _ hh r hr x)
  rcases le_or_gt 0 x with hx|hx
  · exact le_mul_of_one_le_left (test_pos hh.le (hl.le.trans hr) x)
      (one_le_exp_iff.mpr (weight_pos hl (mul_nonneg hh.le hx)).le)
  · simp [weighted,test,hx]

theorem Dom.mem (d : Dom l D) (g : Grid ρ) (hl : 0 < l) (hh : 0 < h) (hu : h ≤ 1)
    (hr : l ≤ r) : MemLp (test h r) 2 ρ := by
  apply ((env_mem g hl hh hu).const_mul D).mono' (test_meas h r).aestronglyMeasurable
  filter_upwards with x
  rw [Real.norm_eq_abs,abs_of_nonneg (test_pos hh.le (hl.le.trans hr) x)]
  exact d.plain hl hh hr x

theorem Dom.wmem (d : Dom l D) (g : Grid ρ) (hl : 0 < l) (hh : 0 < h) (hu : h ≤ 1)
    (hr : l ≤ r) : MemLp (weighted h l r) 2 ρ := by
  have a : Continuous (fun x => exp (weightFn h l x)) := by unfold weightFn; fun_prop
  apply ((env_mem g hl hh hu).const_mul D).mono'
    (a.aestronglyMeasurable.mul (test_meas h r).aestronglyMeasurable)
  filter_upwards with x
  have u : 0 ≤ weighted h l r x := mul_nonneg (exp_pos _).le (test_pos hh.le (hl.le.trans hr) x)
  change ‖weighted h l r x‖ ≤ D*env h l x
  rw [Real.norm_eq_abs,abs_of_nonneg u]
  exact d.control _ hh r hr x

theorem Dom.moment (d : Dom l D) (g : Grid ρ) (hl : 0 < l) (hh : 0 < h) (hu : h ≤ 1)
    (hr : l ≤ r) (v : Space ρ) (hv : Nonneg v) :
    (∫ x, exp (weightFn h l x) * (test h r x * v x) ∂ρ) ≤ D * price l * ‖v‖ := by
  have u : Integrable (fun x => weighted h l r x * v x) ρ :=
    (d.wmem g hl hh hu hr).integrable_mul (Lp.memLp v)
  rw [mul_assoc D]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (env_pair g hl hh hu v) d.pos.le)
  rw [pair,← integral_const_mul]
  simp_rw [← mul_assoc]
  apply integral_mono_ae u
  · exact ((env_mem g hl hh hu).const_mul D).integrable_mul (Lp.memLp v)
  filter_upwards [hv] with x hx
  exact mul_le_mul_of_nonneg_right (d.control h hh r hr x) hx

#print axioms Dom.moment
#print axioms env_norm
end AiryODE

namespace AiryODE
variable {ρ : Measure ℝ} {l r h b : ℝ}

theorem compare_dilations (hl : 0 < l) (hbl : l ≤ b) :
    ∃ D : ℝ, 0 < D ∧ ∀ h > 0, ∀ r ∈ Icc l b, ∀ s ∈ Icc l b,
      ∀ x, exp (-(D* |s-r|)*weightFn h l x)*test h r x ≤ test h s x := by
  obtain ⟨D,hd,u⟩ := variation hl hbl
  refine ⟨D,hd,fun h hh r hr s hs x => ?_⟩
  rcases le_or_gt 0 x with hx|hx
  · have z := mul_le_mul_of_nonneg_left
      (u r hr s hs (h*x) (mul_nonneg hh.le hx)) (sqrt_nonneg h)
    unfold test
    rw [cut_right hx,cut_right hx]
    unfold shape weightFn
    linarith only [z]
  · simp [test,hx]

theorem integrable_weighted {D : ℝ} (d : Dom l D) (g : Grid ρ)
    (hl : 0 < l) (hh : 0 < h) (hu : h ≤ 1) (hr : l ≤ r) (v : Space ρ) :
    Integrable (fun x => exp (weightFn h l x)*(test h r x * v x)) ρ := by
  simp_rw [← mul_assoc]
  exact (d.wmem g hl hh hu hr).integrable_mul (Lp.memLp v)

#print axioms compare_dilations
end AiryODE
