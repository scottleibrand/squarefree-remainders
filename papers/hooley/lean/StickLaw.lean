import StickFixed
import Mathlib.MeasureTheory.Constructions.UnitInterval
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration

/-! A probability space of independent Beta(1,4) stick breaks. -/
open Filter Topology MeasureTheory ProbabilityTheory
open scoped unitInterval
noncomputable section
namespace StickFour
open PrimeLogs

theorem integral_power (d : ℕ) : (∫ v : I, (v:ℝ)^d) = 1/((d:ℝ)+1) := by
  have h := unitInterval.measurePreserving_coe.integral_comp unitInterval.measurableEmbedding_coe
    (fun y => y ^ d)
  refine h.trans ?_
  change (∫ y in Set.Icc (0:ℝ) 1, y^d) = _
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,integral_pow]
  simp

theorem beta_integral (k d : ℕ) :
    (∫ v : I, (v:ℝ)^k * (1-(v:ℝ))^d) = beta k d := by
  induction k generalizing d with
  | zero =>
    have h := unitInterval.measurePreserving_symm.integral_comp
      unitInterval.symmMeasurableEquiv.measurableEmbedding (fun v => (v:ℝ)^d)
    simpa only [pow_zero,one_mul,unitInterval.coe_symm_eq,beta_zero] using
      h.trans (integral_power d)
  | succ k ih =>
    rw [← beta_step, ← ih d, ← ih (d+1), ← integral_sub]
    · apply integral_congr_ae
      filter_upwards with x
      simp only [pow_succ]
      ring
    all_goals
      apply Continuous.integrable_of_hasCompactSupport
      · fun_prop
      exact HasCompactSupport.of_compactSpace _

def density (v : I) : ℝ := 4 * (1-(v:ℝ))^3
def law : Measure I := volume.withDensity (fun v => ENNReal.ofReal (density v))

lemma density_nn (v : I) : 0 ≤ density v := by
  have h := sub_nonneg.mpr v.2.2
  unfold density
  positivity

@[fun_prop] lemma density_cont : Continuous density := by unfold density; fun_prop

instance : IsProbabilityMeasure law := by
  constructor
  have h : (∫ v, density v) = 1 := by
    have b := beta_integral 0 3
    simp only [pow_zero,one_mul,beta_zero] at b
    rw [show density = fun v : I => 4*(1-(v:ℝ))^3 from rfl,integral_const_mul,b]
    norm_num
  rw [law,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (density_cont.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)) (Eventually.of_forall density_nn),h,ENNReal.ofReal_one]

theorem law_moment (k d : ℕ) :
    (∫ v : I, (v:ℝ)^k * (1-(v:ℝ))^d ∂law) = 4 * beta k (3+d) := by
  rw [law,integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top), ← beta_integral,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with v
  rw [ENNReal.toReal_ofReal (density_nn v),smul_eq_mul,density,pow_add]
  ring

abbrev Path := ℕ → I
def sticks : Measure Path := Measure.infinitePi (fun _ => law)
instance : IsProbabilityMeasure sticks := by unfold sticks; infer_instance

def rest (ω : Path) : Path := fun i => ω (i+1)
@[fun_prop] lemma cont_rest : Continuous rest := by unfold rest; fun_prop
@[fun_prop] lemma meas_rest : Measurable rest := cont_rest.measurable

theorem rest_law : sticks.map rest = sticks :=
  Measure.map_infinitePi_infinitePi_of_inj (P:=fun _ : ℕ => law) Nat.succ_injective

theorem independent : IndepFun (fun ω : Path => ω 0) rest sticks := by
  have h : iIndepFun (fun i : ℕ => fun ω : Path => ω i) sticks :=
    iIndepFun_infinitePi (X:=fun _ v => v) (by fun_prop)
  have d : Disjoint ({0} : Set ℕ) (Set.Ioi 0) := by simp
  have e := h.indepFun_set _ _ d (by fun_prop)
  have h₁ : Measurable (fun s : ({0} : Set ℕ) → I => s ⟨0,rfl⟩) := measurable_pi_apply _
  have h₂ : Measurable (fun s : (Set.Ioi (0:ℕ)) → I => fun i : ℕ => s ⟨i+1,Nat.succ_pos i⟩) :=
    Measurable.of_eval fun _ => measurable_pi_apply _
  exact e.comp h₁ h₂

theorem peel (f : I → ℝ) (g : Path → ℝ) (hf : Measurable f) (hg : Measurable g) :
    (∫ ω, f (ω 0) * g (rest ω) ∂sticks) = (∫ v, f v ∂law) * ∫ ω, g ω ∂sticks := by
  have e := (independent.comp hf hg).integral_mul_eq_mul_integral
    (hf.comp (show Measurable (fun ω : Path => ω 0) from measurable_pi_apply _)).aestronglyMeasurable (hg.comp meas_rest).aestronglyMeasurable
  have a := integral_map_of_stronglyMeasurable
    («μ»:=sticks) (measurable_pi_apply 0) hf.stronglyMeasurable
  have b := integral_map_of_stronglyMeasurable («μ»:=sticks) meas_rest hg.stronglyMeasurable
  rw [show sticks.map (fun ω => ω 0) = law from Measure.infinitePi_map_eval (fun _ => law) 0] at a
  rw [rest_law] at b
  rw [a,b]
  exact e

#print axioms beta_integral
#print axioms law_moment
#print axioms peel

end StickFour
