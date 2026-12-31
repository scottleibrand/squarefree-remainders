import AiryAdjoint
import Translations
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving

/-! Supply actual dilation, ODE and boundary flux for the killed upper estimate. -/
noncomputable section
open Real MeasureTheory Set
namespace AiryODE

def φ (s x : ℝ) := F (s*x)
def ψ (s x : ℝ) := s*G (s*x)

theorem dφ (s x : ℝ) : HasDerivAt (φ s) (ψ s x) x := by
  have h := (dF (s*x)).comp x ((hasDerivAt_id' x).const_mul s)
  rw [mul_one,mul_comm] at h
  exact h

theorem dψ (s x : ℝ) : HasDerivAt (ψ s)
    ((s^3*x-(-z*s^2))*φ s x) x := by
  have h := ((dG (s*x)).comp x ((hasDerivAt_id' x).const_mul s)).const_mul s
  convert h using 1
  · funext y; rfl
  · simp only [φ,J]; ring

theorem flux_bound {s h : ℝ} (hs : 0 < s) (hh : 0 < h) :
    ∃ B D : ℝ, ∀ x ≥ 0, |h*(ψ s (x+2*h)/φ s (x+2*h))| ≤ B + D*x := by
  obtain ⟨C,hc,e⟩ := log_bound
  let a := s*(2*h)
  have ha : 0 < a := by unfold a; positivity
  refine ⟨h*s*C*(a⁻¹+2+a),h*s*C*s,fun x hx => ?_⟩
  let t := s*(x+2*h)
  have eq : t = s*x+a := by unfold t a; ring
  have ht : a ≤ t := by rw [eq]; exact le_add_of_nonneg_left (mul_nonneg hs.le hx)
  have h0 := ha.trans_le ht
  have hf := F_pos h0
  have u : √t ≤ 1+t := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_sqrt h0.le]
    nlinarith
  have w : Wt t ≤ t*(a⁻¹+2+t) := by
    have f : 1 ≤ t*a⁻¹ := by rw [← div_eq_mul_inv]; exact (one_le_div ha).mpr ht
    unfold Wt
    linarith only [f,mul_le_mul_of_nonneg_left u h0.le]
  have d : |G t| / F t ≤ C*(a⁻¹+2+t) := by
    apply (div_le_iff₀ hf).mpr
    apply le_of_mul_le_mul_left _ h0
    linarith only [e t h0.le,mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left w hc.le) hf.le]
  change |h*(s*G t/F t)| ≤ _
  rw [abs_mul,abs_div,abs_mul,abs_of_pos hh,abs_of_pos hs,abs_of_pos hf,mul_div_assoc]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left d hs.le) hh.le).trans ?_
  rw [eq]
  exact le_of_eq (by ring)

theorem flux {ρ : Measure ℝ} {s : ℝ} {f : ℝ → ℝ}
    (hs : 0 < s) (zero : ∀ x < 0, f x = 0)
    (mass : Integrable (fun x => f x^2) ρ) (mom : Integrable (fun x => x*f x^2) ρ)
    (h : ℝ) (hh : 0 < h) :
    Integrable (fun x => h * (ψ s (x+2*h) / φ s (x+2*h)) * f x^2) ρ := by
  obtain ⟨B,D,bd⟩ := flux_bound hs hh
  have meas : Measurable (fun x => h * (ψ s (x+2*h) / φ s (x+2*h))) := by
    unfold ψ φ
    exact measurable_const.mul ((measurable_const.mul (cG.measurable.comp
      (measurable_const.mul (measurable_id.add_const _)))).div
        (cF.measurable.comp (measurable_const.mul (measurable_id.add_const _))))
  refine ((mass.const_mul B).add (mom.const_mul D)).mono'
    (meas.aestronglyMeasurable.mul mass.aestronglyMeasurable) ?_
  filter_upwards with x
  change ‖_‖ ≤ B*f x^2 + D*(x*f x^2)
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (sq_nonneg (f x))]
  rcases le_or_gt 0 x with hx|hx
  · linarith only [mul_le_mul_of_nonneg_right (bd x hx) (sq_nonneg (f x))]
  · simp [zero x hx]

#print axioms dφ
#print axioms dψ
#print axioms flux

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {Z : Ω → ℝ} {ρ : Measure ℝ}

theorem shifts {z w : ℝ} (p : MeasurePreserving (fun x => x+z) ρ ρ)
    (q : MeasurePreserving (fun x => x+w) ρ ρ) :
    MeasurePreserving (fun x => x- |z-w|) ρ ρ := by
  have q' : MeasurePreserving (fun x => x-w) ρ ρ :=
    MeasurePreserving.symm (Homeomorph.addRight w).toMeasurableEquiv q
  have p' : MeasurePreserving (fun x => x-z) ρ ρ :=
    MeasurePreserving.symm (Homeomorph.addRight z).toMeasurableEquiv p
  rcases le_total w z with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr h),
      show (fun x => x-(z-w)) = (fun x => x+w) ∘ (fun x => x-z) by
        funext; simp only [Function.comp_apply]; ring]
    exact q.comp p'
  · rw [abs_of_nonpos (sub_nonpos.mpr h),
      show (fun x => x- -(z-w)) = (fun x => x+z) ∘ (fun x => x-w) by
        funext; simp only [Function.comp_apply]; ring]
    exact p.comp q'

theorem jump_integrable (n : ℕ) (h : Integrable Z μ)
    (i : Integrable (fun x => |Z x|^n) μ) :
    Integrable (fun p => NoGap.jump Z p ^ n) (μ.prod μ) := by
  have e : AEStronglyMeasurable (fun p => NoGap.jump Z p ^ n) (μ.prod μ) :=
    (continuous_abs.pow n).comp_aestronglyMeasurable
      (h.aestronglyMeasurable.comp_fst.sub h.aestronglyMeasurable.comp_snd)
  refine (((i.comp_fst μ).add (i.comp_snd μ)).const_mul ((2:ℝ)^n)).mono' e ?_
  filter_upwards with p
  change ‖|Z p.1-Z p.2|^n‖ ≤ 2^n*(|Z p.1|^n+|Z p.2|^n)
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  have b : |Z p.1-Z p.2| ≤ 2 * max |Z p.1| |Z p.2| := by
    linarith [abs_sub (Z p.1) (Z p.2), le_max_left |Z p.1| |Z p.2|,le_max_right |Z p.1| |Z p.2|]
  refine (pow_le_pow_left₀ (abs_nonneg _) b n).trans ?_
  rw [mul_pow]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rcases le_total |Z p.1| |Z p.2| with u|u
  · rw [max_eq_right u]; exact le_add_of_nonneg_left (by positivity)
  · rw [max_eq_left u]; exact le_add_of_nonneg_right (by positivity)

theorem energy_integrable {f : ℝ → ℝ} (hf : MemLp f 2 ρ)
    (p : ∀ z, MeasurePreserving (fun x => x+Z z) ρ ρ)
    (hi : Integrable (fun z => NoGap.move hf (p z)) μ) :
    Integrable (fun q => NoGap.diffEnergy ρ f (NoGap.jump Z q)) (μ.prod μ) := by
  let g := fun x => NoGap.move hf (p x)
  have fun_eq : (fun q => NoGap.diffEnergy ρ f (NoGap.jump Z q)) =
      fun q : Ω × Ω => ‖g q.1-g q.2‖^2 := by
    funext q; exact NoGap.movePair hf (p q.1) (p q.2)
  rw [fun_eq]
  refine (integrable_const (4*(∫ x, f x^2 ∂ρ))).mono'
    ((hi.aestronglyMeasurable.comp_fst.sub hi.aestronglyMeasurable.comp_snd).norm.pow 2) ?_
  filter_upwards with q
  change ‖‖g q.1-g q.2‖^2‖ ≤ _
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  have a (t : Ω) : ‖g t‖^2 = ∫ x, f x^2 ∂ρ := NoGap.moveNorm hf (p t)
  apply (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (g q.1) (g q.2)) 2).trans
  linarith only [a q.1, a q.2, sq_nonneg (‖g q.1‖-‖g q.2‖)]

#print axioms shifts
#print axioms jump_integrable
#print axioms energy_integrable

theorem translation_integrable [ρ.InnerRegularCompactLTTop] [IsLocallyFiniteMeasure ρ]
    {f : ℝ → ℝ} (hf : MemLp f 2 ρ) (hz : Integrable Z μ)
    (p : ∀ z, MeasurePreserving (fun x => x+Z z) ρ ρ) :
    Integrable (fun z => NoGap.move hf (p z)) μ := by
  let S := {t : ℝ // MeasurePreserving (fun x => x+t) ρ ρ}
  let g : S → C(ℝ,ℝ) := fun t => ⟨fun x => x+t.val, by fun_prop⟩
  have gc : Continuous g := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun x : S × ℝ => x.2 + x.1.val)
    exact continuous_snd.add (continuous_subtype_val.comp continuous_fst)
  let u : Ω → S := fun t => ⟨Z t,p t⟩
  have hu : AEMeasurable u μ := hz.aemeasurable.subtype_mk
  have hc := (continuous_const (y := hf.toLp f)).compMeasurePreservingLp gc
    (fun t => t.property) (by norm_num)
  have a : AEStronglyMeasurable (fun z => NoGap.move hf (p z)) μ :=
    hc.comp_aestronglyMeasurable hu.aestronglyMeasurable
  refine (integrable_const ‖hf.toLp f‖).mono' a ?_
  filter_upwards with z
  exact le_of_eq (Lp.norm_compMeasurePreserving (hf.toLp f) (p z))

def chargedFn (a s : ℝ) (u : ℝ → ℝ) (x : ℝ) := exp (-(a*s^3*x)/2) * u x

theorem charged_sq {a s : ℝ} {u : ℝ → ℝ} (x : ℝ) :
    exp (a*s^3*x) * chargedFn a s u x ^ 2 = u x^2 := by
  rw [chargedFn,mul_pow,sq (exp _),← mul_assoc,← exp_add,← exp_add,
    show a*s^3*x+ (-(a*s^3*x)/2 + -(a*s^3*x)/2) = 0 by ring,exp_zero,one_mul]

theorem charged_le {a s : ℝ} (ha : 0 < a) (hs : 0 < s)
    {u : ℝ → ℝ} (zero : ∀ x < 0, u x = 0) (x : ℝ) :
    chargedFn a s u x^2 ≤ u x^2 := by
  rcases le_or_gt 0 x with hx|hx
  · exact (le_mul_of_one_le_left (sq_nonneg _)
      (one_le_exp_iff.mpr (show 0 ≤ a*s^3*x by positivity))).trans (charged_sq x).le
  · simp [chargedFn,zero x hx]

theorem charged_mem {a s : ℝ} (ha : 0 < a) (hs : 0 < s)
    {u : ℝ → ℝ} (hu : MemLp u 2 ρ) (zero : ∀ x < 0, u x = 0) :
    MemLp (chargedFn a s u) 2 ρ := by
  apply hu.of_le
  · exact (show Continuous (fun x => exp (-(a*s^3*x)/2)) by fun_prop).aestronglyMeasurable.mul
      hu.aestronglyMeasurable
  · filter_upwards with x
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    apply le_of_sq_le_sq _ (abs_nonneg _)
    rw [sq_abs,sq_abs]
    exact charged_le ha hs zero x

theorem charged_moment {a s : ℝ} (ha : 0 < a) (hs : 0 < s)
    {u : ℝ → ℝ} (hu : MemLp u 2 ρ) (zero : ∀ x < 0, u x = 0) :
    Integrable (fun x => x * chargedFn a s u x^2) ρ := by
  have hh := (charged_mem ha hs hu zero).integrable_sq
  refine (hu.integrable_sq.div_const (a*s^3)).mono'
    (measurable_id.aestronglyMeasurable.mul hh.aestronglyMeasurable) ?_
  filter_upwards with x
  change ‖x * chargedFn a s u x^2‖ ≤ u x^2/(a*s^3)
  rcases le_or_gt 0 x with hx|hx
  · rw [Real.norm_eq_abs,abs_of_nonneg (by positivity),le_div_iff₀ (by positivity)]
    linarith only [charged_sq (a := a) (s := s) (u := u) x,
      mul_le_mul_of_nonneg_right (add_one_le_exp (a*s^3*x)) (sq_nonneg (chargedFn a s u x)),
      sq_nonneg (chargedFn a s u x)]
  · simp [chargedFn,zero x hx]

#print axioms translation_integrable
#print axioms charged_mem
#print axioms charged_moment

def cost (a s : ℝ) := a*(-z*s^2)
def err (M s : ℝ) := 4 * (3 + (-z)*√(-z/6)) * M * s^3

theorem upper_step [ρ.InnerRegularCompactLTTop] [IsLocallyFiniteMeasure ρ]
    {a s A M : ℝ} (law : Law μ Z a A M) (hs : 0 < s)
    (p : ∀ t, MeasurePreserving (fun x => x+Z t) ρ ρ)
    {u : ℝ → ℝ} (hu : MemLp u 2 ρ) (zero : ∀ x < 0, u x = 0) :
    (1+cost a s)*NoGap.killedSq (∫ t, NoGap.move (charged_mem law.pos hs hu zero) (p t) ∂μ) ≤
      (∫ x, u x^2 ∂ρ) + err M s * (∫ x, u x^2 ∂ρ) := by
  let f := chargedFn a s u
  have hf : MemLp f 2 ρ := charged_mem law.pos hs hu zero
  have hi := translation_integrable hf law.i p
  have j : Integrable (fun q => NoGap.jump Z q ^ 2) (μ.prod μ) :=
    jump_integrable 2 law.i (by simp only [sq_abs]; exact law.i2)
  have hz : 0 < -z := neg_pos.mpr z_neg
  have hroot : (-z*s^2)/6 = (s*√(-z/6))^2 := by
    rw [mul_pow,sq_sqrt (by positivity)]
    ring
  have h0 (x : ℝ) (hx : x < 0) : f x = 0 := by simp [f,chargedFn,zero x hx]
  have H := NoGap.killedStep (μ := μ) (ρ := ρ) (φ := φ s) (ψ := ψ s)
    (α := s^3) (by positivity) (by positivity : 0 ≤ s*√(-z/6)) hroot
    (fun _ hx => F_pos (mul_pos hs hx)) (fun x _ => dφ s x) (fun x _ => dψ s x)
    h0 hu hf (fun _ => rfl) (charged_moment law.pos hs hu zero) law.i law.i2 law.i3
    law.center law.var j (jump_integrable 3 law.i law.i3) p
    (fun q => shifts (p q.1) (p q.2)) (flux hs h0 hf.integrable_sq (charged_moment law.pos hs hu zero))
    (energy_integrable hf p hi) hi
  have le : (∫ x, f x^2 ∂ρ) ≤ ∫ x, u x^2 ∂ρ :=
    integral_mono hf.integrable_sq hu.integrable_sq (charged_le law.pos hs zero)
  have k := mul_le_mul le law.third (integral_nonneg (fun x => pow_nonneg (abs_nonneg _) 3))
    (integral_nonneg (fun x => sq_nonneg _))
  refine H.trans ?_
  unfold err
  linarith only [mul_le_mul_of_nonneg_left k
    (show 0 ≤ 4 * (3 + (-z)*√(-z/6)) * s^3 by positivity)]

#print axioms upper_step
end AiryODE
