import CapCharge
namespace CapHistory
open Real MeasureTheory Set PowerGate AiryClock
noncomputable section

/-- Nonnegative bounded Borel functions. The bound may depend on a
fixed finite problem, but never on the integration variable. -/
structure Pay {X : Type*} [MeasurableSpace X] (f : X → ℝ) : Prop where
  meas : Measurable f
  nn : ∀ a, 0 ≤ f a
  sup : ∃ B : ℝ, 0 ≤ B ∧ ∀ a, f a ≤ B

namespace Pay
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {f g : X → ℝ}

lemma const {c : ℝ} (hc : 0 ≤ c) : Pay (fun _ : X => c) :=
  ⟨measurable_const,fun _ => hc,c,hc,fun _ => le_rfl⟩

lemma unit (m : Measurable f) (h : ∀ a, 0 ≤ f a ∧ f a ≤ 1) : Pay f :=
  ⟨m,fun a => (h a).1,1,zero_le_one,fun a => (h a).2⟩

lemma comp (hf : Pay f) {k : Y → X} (mk : Measurable k) : Pay (fun a => f (k a)) := by
  obtain ⟨b,z,h⟩ := hf.sup
  exact ⟨hf.meas.comp mk,fun _ => hf.nn _,b,z,fun _ => h _⟩

lemma add (hf : Pay f) (hg : Pay g) : Pay (fun x => f x + g x) := by
  obtain ⟨b,z,h⟩ := hf.sup
  obtain ⟨c,t,k⟩ := hg.sup
  exact ⟨hf.meas.add hg.meas,fun _ => add_nonneg (hf.nn _) (hg.nn _),
    b+c,add_nonneg z t,fun x => add_le_add (h x) (k x)⟩

lemma mul (hf : Pay f) (hg : Pay g) : Pay (fun x => f x * g x) := by
  obtain ⟨b,z,h⟩ := hf.sup
  obtain ⟨c,t,k⟩ := hg.sup
  exact ⟨hf.meas.mul hg.meas,fun _ => mul_nonneg (hf.nn _) (hg.nn _),
    b*c,mul_nonneg z t,fun x => mul_le_mul (h x) (k x) (hg.nn x) z⟩

lemma ind (hf : Pay f) {S : Set X} (ms : MeasurableSet S) : Pay (S.indicator f) := by
  obtain ⟨b,z,h⟩ := hf.sup
  refine ⟨hf.meas.indicator ms,fun x => ?_,b,z,fun x => ?_⟩
  · by_cases a : x ∈ S <;> simp [a,hf.nn]
  · by_cases a : x ∈ S <;> simp [a,z,h]

lemma sum {ι : Type*} (S : Finset ι) {u : ι → X → ℝ} (h : ∀ i ∈ S, Pay (u i)) :
    Pay (fun x => ∑ i ∈ S, u i x) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using (const (X:=X) (le_refl (0:ℝ)))
  | @insert i S hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add
      (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

lemma int (hf : Pay f) (μ : Measure X) [IsFiniteMeasure μ] : Integrable f μ := by
  obtain ⟨b,_,h⟩ := hf.sup
  exact (integrable_const b).mono' hf.meas.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => (Real.norm_of_nonneg (hf.nn x)).trans_le (h x))

lemma mean {u : X → Y → ℝ} (hf : Pay (Function.uncurry u))
    (μ : Measure Y) [IsProbabilityMeasure μ] :
    Pay (fun x => ∫ y, u x y ∂μ) := by
  obtain ⟨b,z,h⟩ := hf.sup
  refine ⟨(hf.meas.stronglyMeasurable.integral_prod_right (ν:=μ)).measurable,
    fun x => integral_nonneg (fun y => hf.nn (x,y)),b,z,fun x => ?_⟩
  have w : (∫ _ : Y, b ∂μ) = b := by simp
  exact (integral_mono_of_nonneg (Filter.Eventually.of_forall fun y => hf.nn (x,y))
    (integrable_const b) (Filter.Eventually.of_forall fun y => h (x,y))).trans_eq w
end Pay

structure PDF where
  f : ℝ → ℝ
  m : Measurable f
  n : ∀ y, 0 ≤ f y
  i : Integrable f
  unit : (∫ y, f y) = 1

namespace PDF
variable (D : PDF)
def law := volume.withDensity (fun y => ENNReal.ofReal (D.f y))
instance : IsProbabilityMeasure D.law where
  measure_univ := by
    rw [law,withDensity_apply _ MeasurableSet.univ,setLIntegral_univ,
      ← ofReal_integral_eq_lintegral_ofReal D.i (Filter.Eventually.of_forall D.n),
      D.unit,ENNReal.ofReal_one]

theorem eval {g : ℝ → ℝ}  :
    (∫ y, g y ∂D.law) = ∫ y, D.f y * g y := by
  rw [law,integral_withDensity_eq_integral_toReal_smul D.m.ennreal_ofReal
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (D.n _),smul_eq_mul]

def marks (t : ℝ) : PDF where
  f := mark t
  m := markMeas.comp measurable_prodMk_left
  n := markNN t
  i := markInt t
  unit := markMass t

def delay {v : ℝ} (hv : 0 < v) : PDF where
  f := (Ioi 0).indicator (gap v)
  m := (show Measurable (gap v) by unfold gap; fun_prop).indicator measurableSet_Ioi
  n := by
    intro y
    by_cases a : y ∈ Ioi (0:ℝ) <;> simp only [indicator,a] <;> split <;>
      first | exact nn hv y | exact le_rfl
  i := (integrable_indicator_iff measurableSet_Ioi).mpr (integ hv 0)
  unit := by rw [integral_indicator measurableSet_Ioi,gap_mass hv]

theorem delayEval {v : ℝ} (hv : 0 < v) {g : ℝ → ℝ} :
    (∫ s, g s ∂(delay hv).law) = ∫ s in Ioi 0, gap v s * g s := by
  rw [eval]
  simp only [delay,← indicator_mul_left,integral_indicator measurableSet_Ioi]

theorem positive {v : ℝ} (hv : 0 < v) : ∀ᵐ s ∂(delay hv).law, 0 < s := by
  rw [ae_iff]
  change (delay hv).law (Ioi 0)ᶜ = 0
  rw [law,withDensity_apply _ measurableSet_Ioi.compl]
  apply setLIntegral_eq_zero measurableSet_Ioi.compl
  intro s hs
  change s ∉ Ioi (0:ℝ) at hs
  simp [delay,hs]

theorem markedPay {X : Type*} [MeasurableSpace X] {u : X → ℝ} (mu : Measurable u)
    {g : X → ℝ → ℝ} (hg : Pay (Function.uncurry g)) :
    Pay (fun x => ∫ y, g x y ∂(marks (u x)).law) := by
  obtain ⟨b,z,h⟩ := hg.sup
  refine ⟨?_,fun x => integral_nonneg (fun y => hg.nn (x,y)),b,z,fun x => ?_⟩
  · have eq (x : X) := (marks (u x)).eval (g:=g x)
    simp_rw [eq]
    have m := (markMeas.comp ((mu.comp measurable_fst).prodMk measurable_snd)).mul hg.meas
    exact (m.stronglyMeasurable.integral_prod_right' (ν:=volume)).measurable
  · have a : (∫ _ : ℝ, b ∂(marks (u x)).law) = b := by simp
    exact (integral_mono_of_nonneg (Filter.Eventually.of_forall fun y => hg.nn (x,y))
      (integrable_const b) (Filter.Eventually.of_forall fun y => h (x,y))).trans_eq a

end PDF
end
end CapHistory
