import TripleTerminal
namespace TripleCount
open MeasureTheory Real
open scoped ENNReal
noncomputable section
variable {r k n : ℕ}

/-- A lower bound may be witnessed by a different measurable set on each
fibre. No measurable choice of these sets is required. -/
theorem fibres {R : Set (Times r × Times k)} (hr : MeasurableSet R)
    (fin : MeasureTheory.volume R < ∞) {A : Set (Times r)} (ha : MeasurableSet A)
    {q : ℝ} (hq : 0 ≤ q) {f : Times r → ℝ} (pos : ∀ x, 0 ≤ f x)
    (sectionBound : ∀ x ∈ A, ∃ E : Set (Times k), MeasurableSet E ∧
      (∀ y ∈ E, (x,y) ∈ R) ∧ f x ≤ ∫ _ in E, q) :
    (∫ x in A, f x) ≤ q * MeasureTheory.volume.real R := by
  let g := R.indicator (fun _ => q)
  have pg (z) : 0 ≤ g z := Set.indicator_nonneg (fun _ _ => hq) z
  have valid : Integrable g ((MeasureTheory.volume : Measure (Times r)).prod
      (MeasureTheory.volume : Measure (Times k))) :=
    (integrable_indicator_iff hr).mpr (integrableOn_const fin.ne)
  have eq : q * MeasureTheory.volume.real R = ∫ z, g z := by
    unfold g
    rw [integral_indicator hr,setIntegral_const,smul_eq_mul,mul_comm]
  rw [eq,←integral_indicator ha]
  refine le_trans ?_ (integral_prod _ valid).symm.le
  apply integral_mono_of_nonneg (ae_of_all _ (Set.indicator_nonneg fun x _ => pos x))
    valid.integral_prod_left
  filter_upwards [valid.prod_right_ae] with x hx
  by_cases h : x ∈ A
  · rw [Set.indicator_of_mem h]
    obtain ⟨E,me,incl,he⟩ := sectionBound x h
    refine he.trans ?_
    rw [←integral_indicator me]
    apply integral_mono_of_nonneg (ae_of_all _ (Set.indicator_nonneg fun _ _ => hq)) hx
    refine ae_of_all _ fun y => ?_
    change E.indicator (fun _ => q) y ≤ g (x,y)
    by_cases hy : y ∈ E
    · unfold g
      rw [Set.indicator_of_mem hy,Set.indicator_of_mem (incl y hy)]
    · rw [Set.indicator_of_notMem hy]
      exact pg _
  · rw [Set.indicator_of_notMem h]
    exact integral_nonneg (fun y => pg (x,y))

def join (h : r+k=n) (x : Times r) (y : Times k) : Times n :=
  (splitAt (beginCut h)).symm (x,y)

theorem joinVolume {N : ℕ} {w q : ℝ} (h : r+k=n) (hq : 0 ≤ q)
    {A : Set (Times r)} (ha : MeasurableSet A)
    {f : Times r → ℝ} (pos : ∀ x, 0 ≤ f x)
    (sectionBound : ∀ x ∈ A, ∃ E : Set (Times k), MeasurableSet E ∧
      (∀ y ∈ E, Track N w (arrivals (start N) (join h x y))) ∧ f x ≤ ∫ _ in E, q) :
    (∫ x in A, f x) ≤ q * pathVolume N w n := by
  let S := arrivals (start N) ⁻¹' {t : Times n | Track N w t}
  let e := splitAt (beginCut h)
  let R := e.symm ⁻¹' toMeasurable MeasureTheory.volume S
  have mr : MeasurableSet R := e.symm.measurable (measurableSet_toMeasurable _ S)
  have iden : MeasureTheory.volume R = MeasureTheory.volume {t : Times n | Track N w t} := by
    rw [←(splitPreserve (beginCut h)).measure_preimage mr.nullMeasurableSet]
    change MeasureTheory.volume (e ⁻¹' (e.symm ⁻¹' _)) = _
    rw [←Set.preimage_comp,MeasurableEquiv.symm_comp_self,Set.preimage_id,
      measure_toMeasurable]
    exact gapVolume _ _
  have fin := iden.trans_lt (trackFinite N w n)
  change _ ≤ q * (MeasureTheory.volume {t : Times n | Track N w t}).toReal
  rw [←iden]
  refine fibres mr fin ha hq pos ?_
  intro x hx
  obtain ⟨E,me,good,low⟩ := sectionBound x hx
  exact ⟨E,me,fun y hy => subset_toMeasurable MeasureTheory.volume S (good y hy),low⟩

end
end TripleCount
#print axioms TripleCount.joinVolume
