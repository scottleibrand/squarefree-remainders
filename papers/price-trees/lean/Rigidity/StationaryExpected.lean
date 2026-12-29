import Rigidity.StationaryMeasure
namespace Rigidity
open MeasureTheory Finset Real Filter
open scoped CompactlySupported Topology ENNReal Classical
noncomputable section
variable {X : Type} [MetricSpace X] [CompactSpace X]
  {T : Bool → C(X,X)} {r : Bool → C(X,ℝ)} {d : ℝ}
variable [MeasurableSpace X] [BorelSpace X]

namespace StationaryLaw
variable (P : StationaryLaw T)


omit [CompactSpace X] [BorelSpace X] in
theorem q_le (i : Bool) (x : X) : P.q i x ≤ 1 :=
  (single_le_sum (s:=univ) (f:=fun j => P.q j x) (fun j _ => P.nonneg j x)
    (mem_univ i)).trans_eq (P.total x)

omit [CompactSpace X] [BorelSpace X] in
theorem q_norm (i : Bool) (x : X) : ‖P.q i x‖ ≤ 1 := by
  rw [Real.norm_eq_abs,abs_of_nonneg (P.nonneg i x)]
  exact P.q_le i x

omit [CompactSpace X] [BorelSpace X] in
theorem q_int (i : Bool) : Integrable (P.q i) P.ν :=
  (integrable_const 1).mono' (P.measurable i).aestronglyMeasurable
    (Eventually.of_forall (P.q_norm i))

theorem q_mul_int (i : Bool) (a : C(X,ℝ)) :
    Integrable (fun x => P.q i x * a x) P.ν :=
  (var_integrable a.continuous).bdd_mul (P.measurable i).aestronglyMeasurable
    (Eventually.of_forall (P.q_norm i))

def mix (a : EdgePotential X) (x : X) := ∑ i, P.q i x * a i x

def expected (a : EdgePotential X) := ∫ x, P.mix a x ∂P.ν

theorem mix_int (a : EdgePotential X) : Integrable (P.mix a) P.ν :=
  integrable_finsetSum _ fun i _ => P.q_mul_int i (a i)

theorem expected_sum (a : EdgePotential X) :
    P.expected a = ∑ i, ∫ x, P.q i x * a i x ∂P.ν :=
  integral_finsetSum _ fun i _ => P.q_mul_int i (a i)

theorem expected_add (a b : EdgePotential X) :
    P.expected (a + b) = P.expected a + P.expected b := by
  rw [expected,expected,expected,←integral_add (P.mix_int a) (P.mix_int b)]
  simp [mix,mul_add,sum_add_distrib]

theorem expected_sub (a b : EdgePotential X) :
    P.expected (a - b) = P.expected a - P.expected b := by
  rw [expected,expected,expected,←integral_sub (P.mix_int a) (P.mix_int b)]
  simp [mix,mul_sub,sum_sub_distrib]

omit [CompactSpace X] [BorelSpace X] in
theorem expected_weight (hr : ∀ i x, 0 < r i x) (d : ℝ) :
    P.expected (varWeight hr d) = d * P.cost r := by
  rw [expected,cost,←integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [mix,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  exact mul_left_comm (P.q i x) d (log (r i x))

theorem cost_pos (hr : ∀ i x, 5/2 ≤ r i x) : 0 < P.cost r := by
  have hr' (i : Bool) (x : X) : 0 < r i x := by linarith [hr i x]
  have hi : Integrable (fun x => ∑ i, P.q i x * log (r i x)) P.ν :=
    integrable_finsetSum _ fun i _ => P.q_mul_int i
      ⟨fun x => log (r i x),(r i).continuous.log fun x => (hr' i x).ne'⟩
  have h : log (5/2) ≤ P.cost r := by
    rw [cost,show log (5/2) = ∫ _ : X, log (5/2) ∂P.ν by simp]
    refine integral_mono (integrable_const _) hi (fun x => ?_)
    calc
      _ = ∑ i, P.q i x * log (5/2) := by rw [←sum_mul,P.total,one_mul]
      _ ≤ _ := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
        (log_le_log (by norm_num) (hr i x)) (P.nonneg i x)
  exact (log_pos (by norm_num : (1:ℝ)<5/2)).trans_le h

def edge (i : Bool) := P.ν.withDensity fun x => ENNReal.ofReal (P.q i x)

instance edge_finite (i : Bool) : IsFiniteMeasure (P.edge i) :=
  isFiniteMeasure_of_le P.ν <| (withDensity_mono (μ:=P.ν) (g:=1) (Eventually.of_forall
    (fun x => ENNReal.ofReal_le_one.mpr (P.q_le i x)))).trans_eq withDensity_one

omit [CompactSpace X] [BorelSpace X] in
theorem edge_integral (a : C(X,ℝ)) (i : Bool) :
    (∫ x, a x ∂P.edge i) = ∫ x, P.q i x * a x ∂P.ν := by
  rw [edge,integral_withDensity_eq_integral_toReal_smul (P.measurable i).ennreal_ofReal
    (Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  simp only [smul_eq_mul,ENNReal.toReal_ofReal (P.nonneg i _)]

theorem expected_edge (a : EdgePotential X) :
    P.expected a = ∑ i, ∫ x, a i x ∂P.edge i := by
  rw [P.expected_sum]
  exact sum_congr rfl fun i _ => (P.edge_integral (a i) i).symm

theorem expected_drift (u : C(X,ℝ)) : P.expected (varDrift T u) = 0 := by
  have hh : P.ν = (P.edge true).map (T true) + (P.edge false).map (T false) := by
    simpa only [Fintype.sum_bool,edge] using P.balance
  have ht : (∫ x, u x ∂P.ν) = ∑ i, ∫ x, u (T i x) ∂P.edge i := by
    rw [hh,Fintype.sum_bool,integral_add_measure (var_integrable u.continuous)
      (var_integrable u.continuous),
      integral_map (T true).continuous.measurable.aemeasurable u.continuous.aestronglyMeasurable,
      integral_map (T false).continuous.measurable.aemeasurable u.continuous.aestronglyMeasurable]
  have he : P.expected (fun _ => u) = ∫ x, u x ∂P.ν := by
    simp only [expected,mix,←sum_mul,P.total,one_mul]
  change P.expected ((fun _ => u) - (fun i => u.comp (T i))) = 0
  rw [expected_sub,he,ht,expected_edge,sub_eq_zero]
  rfl

end StationaryLaw

end
end Rigidity
