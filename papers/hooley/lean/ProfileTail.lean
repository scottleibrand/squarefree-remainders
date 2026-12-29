import ProfilePeak

/-! Uniform inversion as the frequency window expands. An integrable
majorant independent of the spatial center controls the lost tail. -/
noncomputable section
open Filter Topology MeasureTheory Real Set DeltaLimit
namespace DivisorProfile

variable {f : ℝ → ℂ} {H : ℝ}

def tail (f : ℝ → ℂ) (R : ℝ) := ∫ u in (Icc (-R) R)ᶜ, ‖f u‖

lemma tail_nonneg (f : ℝ → ℂ) (R : ℝ) : 0 ≤ tail f R :=
  integral_nonneg fun _ => norm_nonneg _

lemma tail_limit (hi : Integrable (fun u => ‖f u‖)) :
    Tendsto (tail f) atTop (𝓝 0) := by
  let s (R : ℝ) := Icc (-R) R
  have hu : (⋃ r : ℝ, s r) = univ := by
    ext t
    exact iff_of_true (mem_iUnion.mpr ⟨|t|,abs_le.mp le_rfl⟩) (mem_univ _)
  have hm : Monotone s := fun _ _ h => Icc_subset_Icc (neg_le_neg h) h
  have e := tendsto_setIntegral_of_monotone (s:=s) (fun _ => measurableSet_Icc) hm
    hi.integrableOn
  rw [hu,setIntegral_univ] at e
  have t := e.const_sub (∫ u, ‖f u‖)
  rw [sub_self] at t
  exact t.congr fun R => sub_eq_of_eq_add' (integral_add_compl measurableSet_Icc hi).symm

lemma inverse_tail (hf : Continuous f) (hi : Integrable (fun u => ‖f u‖)) (R y : ℝ) :
    |inverseOn R f y - invert f y| ≤ tail f R := by
  have h := phaseInt hf.measurable hi y
  unfold inverseOn invert
  rw [← integral_add_compl (s:=Icc (-R) R) measurableSet_Icc h,Complex.add_re,
    sub_add_cancel_left,abs_neg]
  refine (Complex.abs_re_le_norm _).trans ((norm_integral_le_integral_norm _).trans_eq ?_)
  simp only [norm_mul,phase,wave_one,one_mul,tail]

lemma inverse_area (R y : ℝ) (hi : Integrable (fun u => ‖f u‖)) :
    inverseOn R f y ≤ ∫ u, ‖f u‖ := by
  unfold inverseOn
  apply (Complex.re_le_norm _).trans
  refine (norm_integral_le_integral_norm _).trans ?_
  simp only [norm_mul,phase,wave_one,one_mul]
  rw [← integral_add_compl (s:=Icc (-R) R) measurableSet_Icc hi]
  exact le_add_of_nonneg_right (tail_nonneg f R)

theorem finite_peak (hi : Integrable (fun u => ‖f u‖)) (R : ℝ) :
    IsLUB (insert 0 (Set.range (inverseOn R f))) (peak R f) ∧
      peak R f ≤ ∫ u, ‖f u‖ := by
  have ub : (∫ u, ‖f u‖) ∈ upperBounds (insert 0 (Set.range (inverseOn R f))) := by
    rintro _ (rfl|⟨y,rfl⟩)
    · exact integral_nonneg fun _ => norm_nonneg _
    exact inverse_area R y hi
  have hl := isLUB_csSup (insert_nonempty _ _) (show BddAbove (insert 0
    (Set.range (inverseOn R f))) from ⟨_,ub⟩)
  exact ⟨hl,hl.2 ub⟩

lemma lub_close {a b : ℝ → ℝ} {A B e : ℝ}
    (ha : IsLUB (insert 0 (range a)) A) (hb : IsLUB (insert 0 (range b)) B)
    (he : 0 ≤ e) (h : ∀ y, |a y - b y| ≤ e) : A - B ≤ e := by
  apply sub_le_iff_le_add'.mpr
  apply ha.2
  rintro _ (rfl|⟨y,rfl⟩)
  · exact add_nonneg (hb.1 (mem_insert _ _)) he
  have t := hb.1 (mem_insert_of_mem _ (mem_range_self y))
  linarith [(abs_le.mp (h y)).2]

theorem peak_limit (hf : Continuous f) (hi : Integrable (fun u => ‖f u‖))
    (hH : IsLUB (insert 0 (Set.range (invert f))) H) :
    Tendsto (fun R : ℝ => peak R f) atTop (𝓝 H) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero (fun _ => dist_nonneg) ?_ (tail_limit hi)
  intro R
  have hp := (finite_peak hi R).1
  rw [Real.dist_eq]
  exact abs_sub_le_iff.mpr
    ⟨lub_close hp hH (tail_nonneg f R) (inverse_tail hf hi R),
     lub_close hH hp (tail_nonneg f R) (fun y => by rw [abs_sub_comm]; exact inverse_tail hf hi R y)⟩

#print axioms peak_limit
end DivisorProfile
