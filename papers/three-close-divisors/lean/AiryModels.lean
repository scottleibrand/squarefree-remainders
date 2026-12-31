import AiryResult

/-! The grid and translation assumptions of the theorem hold for Lebesgue
and for embedded integer counting measure. Integer jumps need no common span. -/
noncomputable section
open Real Set MeasureTheory
namespace AiryODE

instance lattice_finite : IsLocallyFiniteMeasure lattice where
  finiteAtNhds x := by
    refine ⟨Ioo (x-1) (x+1),Ioo_mem_nhds (by linarith) (by linarith),?_⟩
    rw [lattice,Measure.map_apply (by fun_prop) measurableSet_Ioo,Measure.count_apply_lt_top]
    refine (Set.finite_Icc ⌊x-1⌋ ⌈x+1⌉).subset ?_
    intro n hn
    change (n:ℝ) ∈ Ioo (x-1) (x+1) at hn
    have q := (Int.floor_le (x-1)).trans hn.1.le
    have u := hn.2.le.trans (Int.le_ceil (x+1))
    exact ⟨by exact_mod_cast q,by exact_mod_cast u⟩

theorem lattice_shift (z : ℤ) :
    MeasurePreserving (fun x : ℝ => x+z) lattice lattice := by
  refine ⟨by fun_prop,?_⟩
  have p := (measurePreserving_add_right (Measure.count : Measure ℤ) z).map_eq
  rw [lattice,Measure.map_map (by fun_prop) (by fun_prop)]
  rw [show (fun x : ℝ => x+z) ∘ (fun n : ℤ => (n:ℝ)) =
      (fun n : ℤ => (n:ℝ)) ∘ (fun n => n+z) from by funext n;simp,
    ← Measure.map_map (by fun_prop) (by fun_prop),p]

theorem line_shift (z : ℝ) :
    MeasurePreserving (fun x : ℝ => x+z) volume volume :=
  measurePreserving_add_right _ _

theorem lattice_regular : lattice.InnerRegularCompactLTTop := inferInstance
theorem line_regular : (volume : Measure ℝ).InnerRegularCompactLTTop := inferInstance

#print axioms lattice_finite
#print axioms lattice_shift
#print axioms lattice_regular
#print axioms line_shift
#print axioms line_regular
end AiryODE
