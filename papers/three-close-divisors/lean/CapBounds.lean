import CapDraw
namespace CapHistory.Model
open MeasureTheory Real StefGeom TripleCap Set AiryClock Filter
noncomputable section
variable (M : Model)

lemma sets (x : State) (k : ℕ) : IsCompact (M.Z x k) := ((M.properties x).2 k).1

lemma rangeG (x : State) (y : ℝ) : 1 ≤ M.rel x y ∧ M.rel x y ≤ 3 :=
  rangeRatio (M.Z x) (M.sets x) (M.properties x).1 (M.remaining x) M.K (M.positiveG x _) y

def mult (x : State) (y : ℝ) := live (M.Z x) (M.remaining x) M.K y
def mom (x : State) (y : ℝ) := moment (advance (M.Z x) y M.K)

lemma multBound (x : State) (y : ℝ) : 0 ≤ M.mult x y ∧ M.mult x y ≤ R := by
  change 0 ≤ (1-(M.Z x M.K).indicator (fun _ => (1:ℝ)) y)*gain (M.rel x y) ∧
    (1-(M.Z x M.K).indicator (fun _ => (1:ℝ)) y)*gain (M.rel x y) ≤ R
  by_cases h : y ∈ M.Z x M.K
  · rw [indicator_of_mem h,sub_self,zero_mul]
    exact ⟨le_rfl,(exp_pos _).le⟩
  rw [indicator_of_notMem h,sub_zero,one_mul]
  exact ⟨(exp_pos _).le,exp_le_exp.mpr (by linarith [log_nonneg (M.rangeG x y).1])⟩

lemma momentBound (x : State) (y : ℝ) :
    M.mom x y ≤ 3*moment (M.Z x M.K)+2*y^2*length (M.Z x M.K) := by
  let A := M.Z x M.K
  have c : IsCompact A := M.sets x _
  have sub : side (M.Z x) M.K ⊆ A := by
    have ss (k : ℕ) : side (M.Z x) k ⊆ M.Z x k := by
      cases k with
      | zero => exact empty_subset _
      | succ k => exact (M.properties x).1 (Nat.le_succ k)
    exact ss _
  have inc : advance (M.Z x) y M.K ⊆ addLabel A y := by
    intro z hz
    rcases hz with (u|u)|u
    · exact Or.inl u
    · exact Or.inr (Or.inr (by rw [add_comm]; exact sub u))
    · exact Or.inr (Or.inl (by rw [add_comm]; exact sub u))
  have comp : IsCompact (addLabel A y) :=
    c.union (((Homeomorph.addRight y).isCompact_preimage.mpr c).union
      ((Homeomorph.addRight (-y)).isCompact_preimage.mpr c))
  apply le_trans _ (spread c y)
  exact setIntegral_mono_set (ContinuousOn.integrableOn_compact comp (by fun_prop))
    (Eventually.of_forall fun _ => sq_nonneg _) (Eventually.of_forall inc)

lemma multM (x : State) : Measurable (M.mult x) := by
  change Measurable (fun y => (1-(M.Z x M.K).indicator (fun _ => (1:ℝ)) y)*gain (M.rel x y))
  unfold gain
  have r := M.relM.comp (show Measurable (fun y : ℝ => (x,y)) from measurable_prodMk_left)
  simp only [Function.comp_def] at r
  exact (measurable_const.sub (measurable_const.indicator (M.sets x M.K).measurableSet)).mul
    (((measurable_const.sub r.log).div_const 8).exp)

lemma momM (x : State) : Measurable (M.mom x) := by
  have e (y) : M.mom x y = moment (M.Z (M.step x 0 y) M.K) := by rw [M.update];rfl
  rw [show M.mom x = fun y => moment (M.Z (M.step x 0 y) M.K) from funext e]
  exact (M.momentM _).comp (M.rule.st x 0)

lemma momentNN (x : State) (y : ℝ) : 0 ≤ M.mom x y :=
  integral_nonneg (fun _ => sq_nonneg _)

lemma momentInt (x : State) {t : ℝ} (ht : 0 < t) :
    IntegrableOn (fun y => density t y * M.mom x y) (Icc (-t) t) := by
  have i : IntegrableOn
      (fun y => density t y * (3*moment (M.Z x M.K)+2*y^2*length (M.Z x M.K))) (Icc (-t) t) :=
    ContinuousOn.integrableOn_Icc (by unfold density; fun_prop)
  have md : Continuous (density t) := by unfold density; fun_prop
  apply i.mono' (md.measurable.mul (M.momM x)).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
  simp only [Pi.mul_apply]
  rw [norm_of_nonneg (mul_nonneg (dnn ht hy) (M.momentNN x y))]
  exact mul_le_mul_of_nonneg_left (M.momentBound x y) (dnn ht hy)

lemma multInt (x : State) {t : ℝ} (ht : 0 < t) :
    IntegrableOn (fun y => density t y * M.mult x y) (Icc (-t) t) := by
  have i : IntegrableOn (fun y => density t y * R) (Icc (-t) t) :=
    ContinuousOn.integrableOn_Icc (by unfold density; fun_prop)
  have md : Continuous (density t) := by unfold density; fun_prop
  apply i.mono' (md.measurable.mul (M.multM x)).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
  simp only [Pi.mul_apply]
  rw [norm_of_nonneg (mul_nonneg (dnn ht hy) (M.multBound x y).1)]
  exact mul_le_mul_of_nonneg_left (M.multBound x y).2 (dnn ht hy)
end
end CapHistory.Model
