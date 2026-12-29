import ProfileBand
import ProfileState

/-! A uniform perturbation of a bounded frequency band controls the
supremum over all window centres, including when it is not attained. -/
noncomputable section
open Real Filter Topology MeasureTheory Set DeltaLimit
namespace DivisorProfile

def inverseOn (R : ℝ) (f : ℝ → ℂ) (y : ℝ) :=
  (∫ u in Icc (-R) R, phase y u * f u).re

def peak (R : ℝ) (f : ℝ → ℂ) :=
  sSup (insert 0 (Set.range (inverseOn R f)))

lemma band_eq (R : ℝ) (x n : ℕ) :
    bandHeight R x n = peak R (phi n (log x)⁻¹) := by
  have id : invert (truncatePhi R x n) = inverseOn R (phi n (log x)⁻¹) := by
    funext y
    rw [invert, inverseOn, ← integral_indicator measurableSet_Icc]
    congr 1
    apply integral_congr_ae
    filter_upwards with u
    unfold truncatePhi
    simp only [Set.indicator]
    split <;> simp
  rw [bandHeight,peak,id]

variable {R e : ℝ} {f g : ℝ → ℂ}

lemma inverse_bound (hR : 0 ≤ R) (h : ∀ u, |u| ≤ R → ‖f u‖ ≤ e) (y : ℝ) :
    |inverseOn R f y| ≤ e * (2*R) := by
  unfold inverseOn
  refine (Complex.abs_re_le_norm _).trans ?_
  have hp : volume (Icc (-R) R) < ⊤ := measure_Icc_lt_top
  have b (u : ℝ) (hu : u ∈ Icc (-R) R) : ‖phase y u * f u‖ ≤ e := by
    rw [norm_mul,phase,wave_one,one_mul]
    exact h _ (abs_le.mpr hu)
  refine (norm_setIntegral_le_of_norm_le_const hp b).trans_eq ?_
  rw [Real.volume_real_Icc,max_eq_left (by linarith)]
  ring

lemma peak_bound (hR : 0 ≤ R) (he : 0 ≤ e) (h : ∀ u, |u| ≤ R → ‖f u‖ ≤ e) :
    peak R f ≤ e * (2*R) := by
  refine csSup_le (insert_nonempty _ _) ?_
  rintro _ (rfl | ⟨y,rfl⟩)
  · positivity
  exact (le_abs_self _).trans (inverse_bound hR h y)

private lemma peak_bdd (hR : 0 ≤ R) (hf : Continuous f) :
    BddAbove (insert 0 (Set.range (inverseOn R f))) := by
  obtain ⟨C,hC⟩ := (isCompact_Icc (a:=-R) (b:=R)).exists_bound_of_continuousOn hf.continuousOn
  refine ⟨|C| * (2*R),?_⟩
  rintro _ (rfl | ⟨y,rfl⟩)
  · positivity
  exact (le_abs_self _).trans
    (inverse_bound hR (fun t ht => (hC t (abs_le.mp ht)).trans (le_abs_self C)) y)

lemma peak_nn (hR : 0 ≤ R) (hf : Continuous f) : 0 ≤ peak R f :=
  le_csSup (peak_bdd hR hf) (mem_insert _ _)

private lemma peak_le (hR : 0 ≤ R) (he : 0 ≤ e) (hf : Continuous f) (hg : Continuous g)
    (h : ∀ u, |u| ≤ R → ‖f u - g u‖ ≤ e) :
    peak R f ≤ peak R g + e * (2*R) := by
  refine csSup_le (insert_nonempty _ _) ?_
  rintro _ (rfl | ⟨y,rfl⟩)
  · exact add_nonneg (peak_nn hR hg) (by positivity)
  have b : inverseOn R g y ≤ peak R g :=
    le_csSup (peak_bdd hR hg) (mem_insert_of_mem _ (mem_range_self _))
  have hc : Continuous (phase y) := by unfold phase wave; fun_prop
  have hi : inverseOn R f y - inverseOn R g y = inverseOn R (fun t => f t - g t) y := by
    simp only [inverseOn,← Complex.sub_re,mul_sub]
    exact congrArg Complex.re (integral_sub (μ:=volume.restrict (Icc (-R) R))
      (hc.mul hf).integrableOn_Icc (hc.mul hg).integrableOn_Icc).symm
  have hl := inverse_bound (f:=fun t => f t - g t) hR h y
  rw [← hi] at hl
  linarith [(abs_le.mp hl).2]

theorem peak_diff (hR : 0 ≤ R) (he : 0 ≤ e) (hf : Continuous f) (hg : Continuous g)
    (h : ∀ u, |u| ≤ R → ‖f u - g u‖ ≤ e) :
    |peak R f - peak R g| ≤ e * (2*R) := by
  have a := peak_le hR he hf hg h
  have b := peak_le hR he hg hf (fun u hu => by rw [norm_sub_rev]; exact h u hu)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem peak_cont (hR : 0 < R) {F : Space → ℝ → ℂ}
    (hF : Continuous (fun z : Space × ℝ => F z.1 z.2)) :
    Continuous (fun s => peak R (F s)) := by
  let M : C(Space × Icc (-R) R, ℂ) :=
    ⟨fun z => F z.1 z.2, hF.comp (continuous_fst.prodMk continuous_snd.subtype_val)⟩
  have cont (s : Space) : Continuous (F s) :=
    hF.comp (continuous_const.prodMk continuous_id)
  rw [continuous_iff_continuousAt]
  intro s
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  filter_upwards [Metric.tendsto_nhds.mp (M.curry.continuous.tendsto s)
    (ε/(2*R)) (by positivity)] with t ht
  rw [Real.dist_eq]
  refine lt_of_le_of_lt (peak_diff hR.le dist_nonneg (cont t) (cont s) ?_)
    ((lt_div_iff₀ (by positivity : 0 < 2*R)).mp ht)
  intro u hu
  rw [← dist_eq_norm]
  exact (ContinuousMap.dist_le (dist_nonneg (x:=M.curry t) (y:=M.curry s))).mp le_rfl
    ⟨u,abs_le.mp hu⟩

#print axioms peak_diff
#print axioms peak_cont
end DivisorProfile
