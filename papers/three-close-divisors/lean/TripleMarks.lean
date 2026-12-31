import TripleOrder
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

namespace TripleCount
open Real Filter MeasureTheory Set
noncomputable section

/-- Spatial intensity for uniform marks in (0,exp t) and unit clock. -/
def density (u v y : ℝ) := ∫ t in Ioc u v ∩ Ioi (log y), exp (-t)
def markMass (u v a b : ℝ) := ∫ y in Ioc a b, density u v y

lemma density_le (u v : ℝ) {y : ℝ} (hy : 0 < y) : density u v y ≤ 1/y := by
  have q : density u v y ≤ ∫ t in Ioi (log y), exp (-t) :=
    setIntegral_mono_set (integrableOn_exp_neg_Ioi _) (ae_of_all _ fun _ => (exp_pos _).le)
      (ae_of_all _ fun _ h => h.2)
  rwa [integral_exp_neg_Ioi,exp_neg,exp_log hy,← one_div] at q

lemma mark_le (u v : ℝ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    markMass u v a b ≤ log (b/a) := by
  have i : IntegrableOn (fun y : ℝ => 1/y) (Ioc a b) := by
    apply IntegrableOn.mono_set _ Ioc_subset_Icc_self
    apply ContinuousOn.integrableOn_Icc
    exact continuousOn_const.div continuousOn_id (fun _ h => (ha.trans_le h.1).ne')
  rw [← integral_one_div_of_pos ha (ha.trans_le hab),intervalIntegral.integral_of_le hab]
  apply integral_mono_of_nonneg _ i
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
    exact density_le u v (ha.trans hy.1)
  · exact ae_of_all _ fun _ => integral_nonneg (fun _ => (exp_pos _).le)

def start (N : ℕ) := 10 * log (L N)
def duration (N : ℕ) := T N - 2*start N

/-- Exact mass of one point in each selected cell and no others under the
Poisson product formula, summed once per distinct cell set. -/
def clockMass (N : ℕ) (a b : ℕ → ℝ) (F : Finset Tiles) :=
  exp (-duration N) * ∑ I ∈ F, ∏ i ∈ I,
    markMass (start N) (T N - start N) (a i) (b i)

theorem clock_le {N : ℕ} {a b r} (m : Mesh a b r (L N)) (hl : 0 < L N) (F : Finset Tiles) :
    clockMass N a b F ≤ exp (-duration N) * ∑ I ∈ F, volume a b I := by
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  refine Finset.sum_le_sum fun I _ => Finset.prod_le_prod₀ ?_ ?_
  · intro i _
    exact integral_nonneg fun _ => integral_nonneg fun _ => (exp_pos _).le
  · intro i _
    exact mark_le _ _ ((by positivity : 0 < L N^4).trans_le (m i).1)
      (sub_nonneg.mp (le_trans (by positivity) (m i).2.1))

theorem startCost {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, 2 * start N ≤ ε * L N := by
  filter_upwards [lLimit.eventually (eventually_ge_atTop ((40/ε)^2))] with N h
  have hp : 0 < L N := (by positivity : 0 < (40/ε)^2).trans_le h
  have p : 40/ε ≤ √(L N) := by
    nlinarith [sq_sqrt hp.le,sqrt_nonneg (L N),show 0 < 40/ε by positivity]
  have r := mul_le_mul_of_nonneg_right ((div_le_iff₀ he).mp p) (sqrt_nonneg (L N))
  have j := log_le_rpow_div hp.le (by norm_num : (0:ℝ)<1/2)
  rw [← sqrt_eq_rpow] at j
  unfold start
  nlinarith only [j,r,congrArg (fun z => ε*z) (sq_sqrt hp.le)]

/-- Only the positive-clock estimate remains on this side. -/
def ClockLower (cost s : ℕ → ℝ) : Prop :=
  ∀ A : ℝ, 1 < A → ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
    ∃ a b r F, Mesh a b r (L N) ∧ (∀ I ∈ F, good a b A N (L N) I) ∧
      exp (-cost N - ε*s N) ≤ clockMass N a b F

theorem fromClock {cost s : ℕ → ℝ} (hs : ∀ᶠ N in atTop, L N ≤ s N)
    (h : ClockLower cost s) : Lower cost s := by
  intro A ha ε he
  have e := half_pos he
  filter_upwards [hs,h A ha _ e,startCost e,lLimit.eventually (eventually_gt_atTop 0),
    logLimit.eventually (eventually_gt_atTop 0)] with N sl p z hl hn
  obtain ⟨a,b,r,F,m,ok,w⟩ := p
  refine ⟨a,b,r,F,m,ok,?_⟩
  apply le_of_mul_le_mul_left _ (exp_pos (-duration N))
  apply le_trans _ (w.trans (clock_le m hl F))
  rw [← mul_assoc,← exp_log hn,← exp_add,← exp_add,exp_le_exp]
  change -duration N + T N + _ ≤ _
  unfold duration
  nlinarith
end
end TripleCount
#print axioms TripleCount.clock_le
#print axioms TripleCount.fromClock
