import FiniteLaws

/-! The law of the rooted tree is unchanged after any fixed number
of steps along the flow. The test may be Borel, and all intermediate
observables are bounded even away from the set of full measure. -/
namespace Ties.Link
open MeasureTheory Finset Real Rigidity Filter
open scoped Classical
noncomputable section
variable {g : PriceSpace → ℝ}

lemma first_children (n : ℕ) :
    level (n+1) = hang [true] (level n) ∪ hang [false] (level n) ∧
    Disjoint (hang [true] (level n)) (hang [false] (level n)) := by
  constructor
  · ext w
    cases w with
    | nil => simp [level_mem,hang]
    | cons b w => cases b <;> simp [level_mem,hang]
  apply disjoint_left.mpr
  intro w a b
  obtain ⟨u,_,rfl⟩ := mem_image.mp a
  obtain ⟨v,_,h⟩ := mem_image.mp b
  simp at h

def travel (g : PriceSpace → ℝ) (n : ℕ) (x : PriceSpace) :=
  ∑ w ∈ level n, flow x w * g (view w x)

lemma travel_start : travel g 0 = g := by
  have h : level 0 = {[]} := by ext; simp [level_mem]
  ext x
  rw [travel,h,sum_singleton,flow,view_root,priceAt,one_rpow,one_mul,div_self (cap_pos x).ne',
    one_mul]

lemma along_edge (g : PriceSpace → ℝ) (n : ℕ) (x : PriceSpace) (i : Bool) :
    ∑ w ∈ hang [i] (level n), flow x w * g (view w x) =
    predicted x i * travel g n (priceChild i x) := by
  rw [sum_hang,travel,mul_sum]
  refine sum_congr rfl fun w _ => ?_
  rw [flow_ratio,flow_step,view_append,mul_assoc]
  rfl

theorem travel_next (g : PriceSpace → ℝ) (n : ℕ) (x : PriceSpace) :
    travel g (n+1) x = ∑ i, predicted x i * travel g n (priceChild i x) := by
  rw [travel,(first_children n).1,sum_union (first_children n).2,
    along_edge,along_edge,Fintype.sum_bool]

lemma travel_measurable (m : Measurable g) (n) : Measurable (travel g n) := by
  apply Finset.measurable_fun_sum
  intro w _
  have u := (priceAt_cont w).comp
    (continuous_subtype_val : Continuous fun x : PriceSpace => x.val)
  have v := (u.rpow_const (p:=-blockExponent)
    (fun x => Or.inl (priceAt_pos x.val w).ne')).measurable
  exact ((v.mul (cap_measurable.comp (view_continuous w).measurable)).div cap_measurable).mul
    (m.comp (view_continuous w).measurable)

theorem travel_bounds (b : ∀ x, g x ∈ Set.Icc (0:ℝ) 1) (n) (x) :
    travel g n x ∈ Set.Icc (0:ℝ) 1 := by
  induction n generalizing x with
  | zero => rw [travel_start]; exact b x
  | succ n ih =>
    rw [travel_next]
    exact ⟨sum_nonneg (fun i _ => mul_nonneg (predicted_pos x i).le (ih _).1),
      (sum_le_sum (fun i _ => mul_le_of_le_one_right (predicted_pos x i).le
        (ih _).2)).trans (predicted_total x)⟩

theorem travel_norm (b : ∀ x, g x ∈ Set.Icc (0:ℝ) 1) (n) (x) :
    ‖travel g n x‖ ≤ 1 := by
  rw [Real.norm_eq_abs,abs_of_nonneg (travel_bounds b n x).1]
  exact (travel_bounds b n x).2

theorem stationary_travel (P : Law) (h : P.ratio priceRatio = blockExponent)
    (m : Measurable g) (b : ∀ x, g x ∈ Set.Icc (0:ℝ) 1) (n) :
    (∫ x, travel g n x ∂P.ν) = ∫ x, g x ∂P.ν := by
  induction n with
  | zero => rw [travel_start]
  | succ n ih =>
    apply Eq.trans _ ((advance_eq P (travel_measurable m n) (travel_norm b n)).trans ih)
    apply integral_congr_ae
    filter_upwards [transitions P h] with x v
    simp only [travel_next,advance,v]

#print axioms Ties.Link.travel_next
#print axioms Ties.Link.travel_bounds
#print axioms Ties.Link.stationary_travel
end
end Ties.Link
