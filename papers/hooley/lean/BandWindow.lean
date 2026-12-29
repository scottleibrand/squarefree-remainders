import BandDecay

/-! Compare a truncated inverse transform with smoothed counts simultaneously
at every center, allowing a translation through one full window. -/
open Set MeasureTheory DeltaOrder
noncomputable section
namespace DeltaLimit.Width

lemma sharp_int (R : ℝ) (x n : ℕ) : Integrable (truncatePhi R x n) :=
  (integrable_indicator_iff measurableSet_Icc).mpr
    ((phi_cont n _).integrableOn_Icc)

lemma sharp_lub (R : ℝ) (x n : ℕ) :
    IsLUB (insert 0 (range (invert (truncatePhi R x n)))) (bandHeight R x n) := by
  refine isLUB_csSup ⟨0,mem_insert _ _⟩ ?_
  refine ⟨∫ u, ‖truncatePhi R x n u‖, ?_⟩
  rintro _ (rfl | ⟨y,rfl⟩)
  · exact integral_nonneg fun _ => norm_nonneg _
  · exact invBound _ _

lemma sharp_nn (R : ℝ) (x n : ℕ) : 0 ≤ bandHeight R x n :=
  (sharp_lub R x n).1 (mem_insert _ _)

variable {d : ℝ}

lemma phase_error (A : Cut d) {L w y t : ℝ} (R : ℝ) (n : ℕ)
    (h : |y-t| ≤ w*L⁻¹) (u : ℝ) :
    ‖phase y u * bandFn A L n u -
      phase t u * (phi n L⁻¹ u * mask R u)‖ ≤ diffFn A w R L n u := by
  have hd : ‖phase y u - phase t u‖ ≤ wiggle w L u := by
    refine (wave_dist _ _).trans (min_le_min le_rfl ?_)
    rw [← mul_sub, abs_mul]
    exact mul_le_mul_of_nonneg_left (h.trans (le_abs_self _)) (abs_nonneg _)
  rw [bandFn,show phase y u * (phi n L⁻¹ u * A.J (u*L⁻¹)) -
      phase t u * (phi n L⁻¹ u * mask R u) = phi n L⁻¹ u *
      (phase y u * (A.J (u*L⁻¹) - mask R u) + (phase y u - phase t u) * mask R u) by ring,
    norm_mul]
  refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans ?_) (norm_nonneg _)
  rw [norm_mul,norm_mul,show ‖phase y u‖ = 1 from wave_one _,one_mul]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hd (norm_nonneg _))

theorem window_error {A : Cut d} {R w : ℝ} {x : ℕ} (hx : 0 < Real.log x)
    (hR : R ≤ A.B*Real.log x) (n : ℕ) (y t : ℝ)
    (h : |y*(Real.log x)⁻¹ - t| ≤ w*(Real.log x)⁻¹) :
    |(cloud n hx).smooth (invert A.J) y - invert (truncatePhi R x n) t| ≤
      err A w R x n := by
  have h1 := bandInt A hx n
  have h2 := sharp_int R x n
  have i := phaseInt (X := bandFn A (Real.log x) n)
    ((phi_cont n _).measurable.mul (A.ct.measurable.comp (measurable_id.mul measurable_const)))
    h1.norm (y*(Real.log x)⁻¹)
  have j := phaseInt (X := truncatePhi R x n)
    ((phi_cont n _).measurable.indicator measurableSet_Icc) h2.norm t
  rw [smooth_formula A]
  change |invert (bandFn A (Real.log x) n) (y*(Real.log x)⁻¹) - invert (truncatePhi R x n) t| ≤ _
  unfold invert
  rw [← Complex.sub_re, ← integral_sub i j]
  refine (Complex.abs_re_le_norm _).trans ((norm_integral_le_integral_norm _).trans ?_)
  refine integral_mono (i.sub j).norm (diff_int w hx hR n) (fun u => ?_)
  dsimp only
  rw [isMasked]
  exact phase_error A R n h u


theorem sandwich {A : Cut d} {R w : ℝ} {x : ℕ} (hx : 0 < Real.log x)
    (hR : R ≤ A.B*Real.log x) (hw : 0 < w) (hd : 0 ≤ d) (hd1 : d < 1) (n : ℕ) :
    w * bandHeight R x n ≤ (cloud n hx).peak w + w * err A w R x n ∧
    (cloud n hx).peak w ≤ factor w d * (bandHeight R x n + err A w R x n) := by
  have en : 0 ≤ err A w R x n := integral_nonneg (diff_nn _ _ _ _ _)
  have hl := sharp_lub R x n
  have hn := (cloud n hx).peak_nn w
  constructor
  · apply (le_div_iff₀' hw).mp
    apply hl.2
    rintro _ (rfl | ⟨t,rfl⟩)
    · positivity
    rw [le_div_iff₀' hw]
    let a := t / (Real.log x)⁻¹
    have h (y : ℝ) (hy : y ∈ Ioc a (a+w)) :
        invert (truncatePhi R x n) t - err A w R x n ≤ (cloud n hx).smooth (invert A.J) y := by
      have hL : 0 < (Real.log x)⁻¹ := by positivity
      have hy1 := (div_lt_iff₀ hL).mp hy.1
      have hy2 := mul_le_mul_of_nonneg_right hy.2 hL.le
      unfold a at hy2
      rw [add_mul, div_mul_cancel₀ _ hL.ne'] at hy2
      have hi : |y*(Real.log x)⁻¹ - t| ≤ w*(Real.log x)⁻¹ := by
        rw [abs_of_pos (sub_pos.mpr hy1)]
        linarith
      linarith only [(abs_le.mp (window_error hx hR n y t hi)).1]
    have hv := (setIntegral_mono_on
      (integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top))
      ((cloud n hx).smooth_int A.noise).integrableOn measurableSet_Ioc h).trans
        ((cloud n hx).lower A.noise a w)
    rw [Cloud.len _ _ _ hw.le] at hv
    linarith only [hv]
  · refine (cloud n hx).top_bound hw.le hd hd1 A.noise A.tail (sharp_nn R x n) en ?_
    intro y
    have e := (abs_le.mp (window_error (w := w) hx hR n y (y*(Real.log x)⁻¹)
      (by simp; positivity))).2
    have m := hl.1 (mem_insert_of_mem _ (mem_range_self (y*(Real.log x)⁻¹)))
    linarith only [e,m]
#print axioms sandwich

end DeltaLimit.Width
