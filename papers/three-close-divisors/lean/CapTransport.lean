import CapBounds
namespace CapHistory.Model
open MeasureTheory Real StefGeom TripleCap Set AiryClock Filter PowerGate
noncomputable section
variable (M : Model)
def core (x : State) (s y : ℝ) :=
  density (clock x s) y * M.mult x y
def top (x : State) (s y : ℝ) :=
  amp x * (M.core x s y + 63/50*(R*((density (clock x s) y * M.mom x y)/(clock x s)^3)))
def pay (x : State) (s y : ℝ) := M.weight x s y * value M.search (M.step x s y)

lemma valueNN (x : State) : 0 ≤ value M.search x :=
  add_nonneg (exp_pos _).le (M.search.nonneg x)
lemma payNN (x : State) (s y : ℝ) : 0 ≤ M.pay x s y :=
  mul_nonneg (M.rule.nn x s y) (M.valueNN _)

lemma liveEq (x : State) (s y : ℝ) (inside : y ∈ zone x s) (h : x.1 < M.horizon) :
    M.pay x s y = amp x * (M.core x s y +
      63/50*(M.mult x y * (density (clock x s) y * M.mom x y / (clock x s)^3))) := by
  have f : M.mult x y = (1-(M.Z x M.K).indicator (fun _ => (1:ℝ)) y)*gain (M.rel x y) := rfl
  have e : value M.search (M.step x s y) =
      amp (M.step x s y)+amp (M.step x s y)*(63/50*(M.mom x y/(clock x s)^3)) := by
    change amp _ + amp _ * (63/50*(moment (M.Z (M.step x s y) M.K)/(clock x s)^3)) = _
    rw [update]; rfl
  unfold pay core
  rw [e,M.ampStep,f]
  by_cases hy : y ∈ M.Z x M.K
  · have z : y ∉ M.allowed x s := fun r => r.2.2 hy
    rw [weight,indicator_of_notMem z,indicator_of_mem hy]
    ring
  · have z : y ∈ M.allowed x s := ⟨h,inside,hy⟩
    rw [weight,indicator_of_mem z,indicator_of_notMem hy]
    ring

lemma bound (x : State) (s y : ℝ) (inside : y ∈ zone x s) :
    M.pay x s y ≤ M.top x s y := by
  have ht : 0 < clock x s := exp_pos _
  have hn := dnn ht inside
  have hr := div_nonneg (mul_nonneg hn (M.momentNN x y)) (pow_nonneg ht.le 3)
  by_cases h : x.1 < M.horizon
  · rw [M.liveEq x s y inside h]
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (M.multBound x y).2 hr) (by norm_num))) (exp_pos _).le
  · have z : y ∉ M.allowed x s := fun r => h r.1
    rw [pay,weight,indicator_of_notMem z,zero_mul]
    exact mul_nonneg (exp_pos _).le (add_nonneg (mul_nonneg hn (M.multBound x y).1)
      (mul_nonneg (by norm_num) (mul_nonneg (exp_pos _).le hr)))

lemma topInt (x : State) (s : ℝ) : IntegrableOn (M.top x s) (zone x s) := by
  have ht : 0 < clock x s := exp_pos _
  exact ((M.multInt x ht).add ((((M.momentInt x ht).div_const
    ((clock x s)^3)).const_mul R).const_mul (63/50))).const_mul (amp x)

lemma payInt (x : State) (s : ℝ) : IntegrableOn (M.pay x s) (zone x s) := by
  apply (M.topInt x s).mono'
  · exact ((M.rule.wt x s).mul (M.valM.comp (M.rule.st x s))).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
  exact (norm_of_nonneg (M.payNN x s y)).trans_le (M.bound x s y hy)

lemma supportPay (x : State) (s : ℝ) : M.pay x s = (zone x s).indicator (M.pay x s) := by
  funext y
  by_cases i : y ∈ zone x s
  · rw [indicator_of_mem i]
  · have h : y ∉ M.allowed x s := fun z => i z.2.1
    rw [indicator_of_notMem i,pay,weight,indicator_of_notMem h,zero_mul]

lemma markInt (x : State) (s : ℝ) : Integrable (value M.search) (M.search.mark x s) := by
  apply (M.rule.integ x s M.valM).mpr
  change Integrable (M.pay x s)
  rw [M.supportPay x s]
  exact (integrable_indicator_iff measurableSet_Icc).mpr (M.payInt x s)

lemma evalTop (x : State) (s : ℝ) :
    (∫ y, value M.search y ∂M.search.mark x s) ≤ amp x *
      ((∫ y in zone x s, M.core x s y) + 63/50*(R*((∫ y in zone x s,
        density (clock x s) y * M.mom x y) / (clock x s)^3))) := by
  have ht : 0 < clock x s := exp_pos _
  change (∫ y, value M.search y ∂M.rule.kernel x s) ≤ _
  rw [M.rule.eval x s M.valM]
  change (∫ y, M.pay x s y) ≤ _
  rw [M.supportPay, integral_indicator (show MeasurableSet (zone x s) from measurableSet_Icc)]
  apply (setIntegral_mono_on (M.payInt x s) (M.topInt x s) measurableSet_Icc (M.bound x s)).trans
  have i : IntegrableOn (M.core x s) (zone x s) := M.multInt x ht
  have j : IntegrableOn (fun y => 63/50*(R*(density (clock x s) y * M.mom x y /
      (clock x s)^3))) (zone x s) :=
    (((M.momentInt x ht).div_const _).const_mul _).const_mul _
  unfold top
  rw [integral_const_mul,integral_add i j,integral_const_mul,integral_const_mul,integral_div]

def data {w : ℝ} (hp : 0 < w) (hw : w ≤ 9867/10000) : Draw.Data M.search w where
  rule := M.rule
  law := rfl
  ma := M.aM
  mb := M.bM
  pos := fun _ => (exp_pos _).le
  int := fun x s _ => M.markInt x s
  mean := fun x s _ => cappedLocal M.search w hp hw x s (clock x s) (exp_pos _)
    (M.Z x) (M.sets x) (M.properties x).1 (M.remaining x) M.K
    (M.positiveG x _) (exp_pos _).le (M.decay x s) (M.evalTop x s)

theorem stopped {v δ : ℝ} (D : Two v δ) (hw : v+2*δ ≤ 9867/10000)
    (T : ℝ) (e n i : ℕ) (t : ℝ) (ht : t ≤ T) (x : State)
    (count : i+(e+n) = D.N) :
    D.plan.run M.search T e n i t x ≤ D.plan.norm (e+n) i t * value M.search x := by
  have hp : 0 < v+2*δ := by linarith [D.hv,D.hd]
  exact D.restart M.search T ((M.data hp hw).regular D.gates T) e n i t ht x count
end
end CapHistory.Model
#print axioms CapHistory.Model.markInt
#print axioms CapHistory.Model.evalTop
#print axioms CapHistory.Model.stopped
