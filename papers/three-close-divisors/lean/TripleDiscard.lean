import TripleWall
namespace TripleCount
open MeasureTheory Real Finset
noncomputable section
variable {r : ℕ}

lemma visitsCont (d : ℕ → ℝ) : Continuous (visits (r:=r) d) := by
  have g (i : ℕ) : Continuous (fun x : Times r => gaps x i) := by
    by_cases h : i < r <;> simp [gaps,h] <;> fun_prop
  unfold visits walk
  fun_prop

lemma chargedCont (d : ℕ → ℝ) : Continuous (charged (n:=r) d) := by
  have g (i : ℕ) : Continuous (fun x : Times r => gaps x i) := by
    by_cases h : i < r <;> simp [gaps,h] <;> fun_prop
  unfold charged proposal charge walk
  fun_prop

/-- A first moment suffices even with the area charge. No independence is
assumed between the visits and the endpoints. -/
theorem discard {M : ℝ} (pm : 0 < M) {d : ℕ → ℝ} (hd : ∀ i < r, 0 < d i)
    {A : Set (Times r)} (ma : MeasurableSet A) {R : ℝ}
    (box : A ⊆ Set.Icc 0 (fun _ => R))
    (moment : (∫ x in A, charged d x * visits d x) ≤ M * weightIntegral d A) :
    ∃ E ⊆ A, MeasurableSet E ∧ (∀ x ∈ E, visits d x ≤ 2*M) ∧
      weightIntegral d A / 2 ≤ weightIntegral d E := by
  let V := {x : Times r | visits d x ≤ 2*M}
  have mv : MeasurableSet V := measurableSet_le (visitsCont d).measurable measurable_const
  have a : IntegrableOn (charged d) A :=
    ((chargedCont d).locallyIntegrable.integrableOn_isCompact isCompact_Icc).mono_set box
  have b : IntegrableOn (fun x => charged d x * visits d x) A :=
    (((chargedCont d).mul (visitsCont d)).locallyIntegrable.integrableOn_isCompact
      isCompact_Icc).mono_set box
  refine ⟨A ∩ V,Set.inter_subset_left,ma.inter mv,fun x hx => hx.2,?_⟩
  have cmp : (2*M) * weightIntegral d A ≤
      (∫ x in A, charged d x * visits d x) + (2*M) * weightIntegral d (A ∩ V) := by
    unfold weightIntegral
    rw [←setIntegral_indicator mv,←integral_const_mul,←integral_const_mul,
      ←integral_add b ((a.indicator mv).const_mul _)]
    apply integral_mono (a.const_mul _) (b.add ((a.indicator mv).const_mul _))
    intro x
    change 2*M*charged d x ≤ charged d x * visits d x + 2*M*V.indicator (charged d) x
    have pos : 0 ≤ charged d x := mul_nonneg (proposalPos hd x) (exp_pos _).le
    by_cases hx : x ∈ V
    · rw [Set.indicator_of_mem hx]
      have vi : 0 ≤ visits d x := sum_nonneg fun _ _ => (exp_pos _).le
      exact le_add_of_nonneg_left (mul_nonneg pos vi)
    · rw [Set.indicator_of_notMem hx,mul_zero,add_zero,mul_comm]
      exact mul_le_mul_of_nonneg_left (le_of_not_ge hx) pos
  apply le_of_mul_le_mul_left _ pm
  linarith only [moment,cmp]

lemma centralBox {v C t : ℝ} {m : ℕ} (hv : 0 < v) {A : Set (Times r)}
    (good : ∀ x ∈ A, (∀ i, 0 ≤ x i) ∧ |v*(t-totalGap x)-m| ≤ C*√(m:ℝ)) :
    A ⊆ Set.Icc 0 (fun _ => t+(C*√(m:ℝ)-m)/v) := by
  intro x hx
  obtain ⟨pos,h⟩ := good x hx
  refine ⟨pos,fun i => ?_⟩
  refine (single_le_sum (f:=x) (fun j _ => pos j) (mem_univ i)).trans ?_
  change totalGap x ≤ t+(C*√(m:ℝ)-m)/v
  rw [←sub_le_iff_le_add',le_div_iff₀ hv]
  linarith [(abs_le.mp h).1]
end
end TripleCount
#print axioms TripleCount.discard
#print axioms TripleCount.centralBox
