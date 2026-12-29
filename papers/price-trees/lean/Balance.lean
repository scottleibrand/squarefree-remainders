import Rigidity.Stationary

/-! Expectations of bounded Borel tests under a stationary law,
including the inheritance of almost-sure facts along a positive edge. -/
namespace Ties.Link
open MeasureTheory Filter Real Finset Rigidity
open scoped ENNReal
noncomputable section
variable {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  {T : Bool → C(X,X)} (P : StationaryLaw T) {f : X → ℝ} {b : ℝ}

omit [BorelSpace X] in
lemma balance_eq : P.ν = (P.edge true).map (T true) + (P.edge false).map (T false) := by
  simpa only [Fintype.sum_bool,StationaryLaw.edge] using P.balance

def advance (f : X → ℝ) (x : X) := ∑ i, P.q i x * f (T i x)

omit [MetricSpace X] [BorelSpace X] in
lemma integrable_test (m : Measurable f) (a : ∀ x, ‖f x‖ ≤ b)
    (ν : Measure X) [IsFiniteMeasure ν] : Integrable f ν :=
  (integrable_const b).mono' m.aestronglyMeasurable (Eventually.of_forall a)

lemma advance_int (m : Measurable f) (a : ∀ x, ‖f x‖ ≤ b) (i) :
    Integrable (fun x => P.q i x * f (T i x)) P.ν :=
  (integrable_test (m.comp (T i).continuous.measurable)
    (fun x => a (T i x)) P.ν).bdd_mul (P.measurable i).aestronglyMeasurable
      (Eventually.of_forall (P.q_norm i))

lemma advance_integrable (m : Measurable f) (a : ∀ x, ‖f x‖ ≤ b) :
    Integrable (advance P f) P.ν :=
  integrable_finsetSum _ (fun i _ => advance_int P m a i)

lemma advance_eq (m : Measurable f) (a : ∀ x, ‖f x‖ ≤ b) :
    (∫ x, advance P f x ∂P.ν) = ∫ x, f x ∂P.ν := by
  have e (i) : (∫ x, f x ∂(P.edge i).map (T i)) =
      ∫ x, P.q i x * f (T i x) ∂P.ν := by
    rw [integral_map (T i).continuous.measurable.aemeasurable m.aestronglyMeasurable,
      StationaryLaw.edge,integral_withDensity_eq_integral_toReal_smul (P.measurable i).ennreal_ofReal
        (Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
    simp only [smul_eq_mul,ENNReal.toReal_ofReal (P.nonneg i _)]
  unfold advance
  rw [integral_finsetSum _ (fun i _ => advance_int P m a i),Fintype.sum_bool,←e,←e,
    ←integral_add_measure (integrable_test m a _) (integrable_test m a _),←balance_eq P]

theorem child_ae {Q : X → Prop} (h : ∀ᵐ x ∂P.ν, Q x)
    (i) (a : ∀ᵐ x ∂P.ν, 0 < P.q i x) : ∀ᵐ x ∂P.ν, Q (T i x) := by
  have b : (P.edge i).map (T i) ≤ P.ν := by
    rw [balance_eq P]
    cases i
    · exact Measure.le_add_left le_rfl
    exact Measure.le_add_right le_rfl
  have k : ∀ᵐ x ∂P.edge i, Q (T i x) :=
    ae_of_ae_map (T i).continuous.measurable.aemeasurable (h.filter_mono (ae_mono b))
  rw [StationaryLaw.edge,ae_withDensity_iff (P.measurable i).ennreal_ofReal] at k
  filter_upwards [k,a] with x u t
  exact u (ENNReal.ofReal_pos.mpr t).ne'

#print axioms Ties.Link.advance_eq
#print axioms Ties.Link.child_ae
end
end Ties.Link
