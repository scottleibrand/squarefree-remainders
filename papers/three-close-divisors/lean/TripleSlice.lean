import TripleErlang

namespace TripleCount
open Finset MeasureTheory
open scoped ENNReal
noncomputable section
def simplex (n : ℕ) (t : ℝ) : Set (Times n) := {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ t}
def shell (n : ℕ) (E : Set ℝ) : Set (Times n) := {x | (∀ i, 0 ≤ x i) ∧ (∑ i, x i) ∈ E}
def layer (n : ℕ) (E : Set ℝ) : Set (ℝ × Times n) :=
  {z | z.1 ∈ E ∧ z.2 ∈ simplex n z.1}
def rawLayer (n : ℕ) (E : Set ℝ) : Set (ℝ × Times n) :=
  {z | (z.1 + ∑ i, z.2 i, z.2) ∈ layer n E}

lemma layers (n : ℕ) {E : Set ℝ} (he : MeasurableSet E) : MeasurableSet (layer n E) := by
  change MeasurableSet {z : ℝ × Times n | z.1 ∈ E ∧ (∀ i, 0 ≤ z.2 i) ∧ (∑ i, z.2 i) ≤ z.1}
  simp only [Set.ofPred_and,Set.ofPred_forall]
  refine (he.preimage measurable_fst).inter (MeasurableSet.inter (MeasurableSet.iInter fun i => ?_) ?_)
  · exact measurableSet_le measurable_const (by fun_prop)
  · exact measurableSet_le (by fun_prop) measurable_fst

theorem slice (n : ℕ) {E : Set ℝ} (he : MeasurableSet E) :
    MeasureTheory.volume (shell (n+1) E) =
      ∫⁻ t in E, MeasureTheory.volume (simplex n t) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0
  let μ := (MeasureTheory.volume : Measure ℝ).prod (MeasureTheory.volume : Measure (Times n))
  have r : shell (n+1) E = e ⁻¹' rawLayer n E := by
    ext x
    have de : e x = (x 0, fun i : Fin n => x i.succ) := by
      change (x 0, fun i : Fin n => x ((0 : Fin (n+1)).succAbove i)) = _
      simp
    simp only [Set.mem_preimage,de,shell,rawLayer,layer,simplex,Set.mem_ofPred_eq,
      Fin.sum_univ_succ,Fin.forall_fin_succ]
    simp only [le_add_iff_nonneg_left]
    tauto
  have mp : MeasurePreserving e MeasureTheory.volume μ :=
    volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0
  have h := layers n he
  have hr : MeasurableSet (rawLayer n E) :=
    h.preimage (show Measurable (fun z : ℝ × Times n => (z.1 + ∑ i, z.2 i, z.2)) by fun_prop)
  have changeVar : μ (rawLayer n E) = μ (layer n E) := by
    unfold μ
    rw [Measure.prod_apply_symm hr,Measure.prod_apply_symm h]
    apply lintegral_congr
    intro y
    exact measure_preimage_add_right MeasureTheory.volume (∑ i, y i)
      ((fun x => (x,y)) ⁻¹' layer n E)
  rw [r,mp.measure_preimage_emb e.measurableEmbedding,changeVar]
  unfold μ
  rw [Measure.prod_apply h,← lintegral_indicator he]
  apply lintegral_congr
  intro x
  by_cases hx : x ∈ E
  · rw [Set.indicator_of_mem hx]
    simp [layer,hx]
  · simp [layer,hx]
end
end TripleCount
#print axioms TripleCount.slice

namespace TripleCount
open Finset MeasureTheory
open scoped ENNReal

theorem simplexVolume (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    MeasureTheory.volume (simplex n t) = ENNReal.ofReal (t^n / n.factorial) := by
  induction n generalizing t with
  | zero =>
    have e : simplex 0 t = Set.univ.pi (fun _ : Fin 0 => (Set.univ : Set ℝ)) := by
      ext x;simp [simplex,ht]
    rw [e,volume_pi_pi]
    simp
  | succ n ih =>
    have e : simplex (n+1) t = shell (n+1) (Set.Icc 0 t) := by
      ext x
      change ((∀ i, 0 ≤ x i) ∧ _) ↔ ((∀ i, 0 ≤ x i) ∧ 0 ≤ ∑ i, x i ∧ _)
      exact ⟨fun h => ⟨h.1,sum_nonneg fun i _ => h.1 i,h.2⟩,fun h => ⟨h.1,h.2.2⟩⟩
    rw [e,slice n measurableSet_Icc]
    have a : IntegrableOn (fun x : ℝ => x^n/(n.factorial:ℝ)) (Set.Icc 0 t) :=
      (by fun_prop : Continuous (fun x : ℝ => x^n/(n.factorial:ℝ))).integrableOn_Icc
    have b : ∀ᵐ x ∂(MeasureTheory.volume.restrict (Set.Icc 0 t)), 0 ≤ x := by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx using hx.1
    calc
      _ = ∫⁻ x in Set.Icc 0 t, ENNReal.ofReal (x^n / (n.factorial:ℝ)) := by
        apply lintegral_congr_ae
        filter_upwards [b] with x hx using ih hx
      _ = ENNReal.ofReal (∫ x in Set.Icc 0 t, x^n / (n.factorial:ℝ)) := by
        apply (ofReal_integral_eq_lintegral_ofReal a _).symm
        filter_upwards [b] with x hx
        exact div_nonneg (pow_nonneg hx _) (by positivity)
      _ = _ := by
        rw [integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le ht,
          intervalIntegral.integral_div,integral_pow,zero_pow (by omega : n+1 ≠ 0),
          sub_zero,Nat.factorial_succ]
        push_cast
        congr 1; field_simp

end TripleCount
#print axioms TripleCount.simplexVolume
