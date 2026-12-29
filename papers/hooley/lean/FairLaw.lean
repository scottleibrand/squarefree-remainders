import Height
import Mathlib.Probability.ProductMeasure
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.MeasureTheory.Integral.Pi

/-! The fair subset-sum distribution of a fixed mass partition.
This is conditional on the partition; the bits, not the masses, are random. -/
open MeasureTheory ProbabilityTheory Filter Topology Finset
noncomputable section
namespace DeltaLimit.Fair

def coin : Measure Bool := bernoulliMeasure false true ⟨1/2, by norm_num, by norm_num⟩
instance : IsProbabilityMeasure coin := by unfold coin; infer_instance

abbrev Sample := ℕ → Bool
def toss : Measure Sample := Measure.infinitePi (fun _ : ℕ => coin)
instance : IsProbabilityMeasure toss := by unfold toss; infer_instance

def addend (t : ℝ) (b : Bool) : ℝ := if b then t else 0
def selected (p : ℕ → ℝ) (ω : Sample) := ∑' j, addend (p j) (ω j)
def law (p : ℕ → ℝ) := toss.map (selected p)

variable {p : ℕ → ℝ}

theorem addend_sum (hp : HasSum p 1) (ω : Sample) :
    HasSum (fun j => addend (p j) (ω j)) (selected p ω) := by
  refine (Summable.of_norm_bounded hp.summable.abs (fun j => ?_)).hasSum
  simp only [Real.norm_eq_abs,addend]
  split <;> simp

theorem selected_meas (hp : HasSum p 1) : Measurable (selected p) := by
  refine measurable_of_tendsto_metrizable (f := fun N (ω : Sample) =>
    ∑ j ∈ range N, addend (p j) (ω j)) ?_ ?_
  swap
  · apply tendsto_pi_nhds.mpr
    intro ω
    exact (addend_sum hp ω).tendsto_sum_nat
  intro N
  exact Finset.measurable_sum _ fun i _ =>
    (measurable_of_countable (addend (p i))).comp (measurable_pi_apply i)

theorem selected_mem (hp : HasSum p 1) (hn : ∀ j, 0 ≤ p j) (ω : Sample) :
    selected p ω ∈ Set.Icc (0:ℝ) 1 := by
  constructor
  · exact tsum_nonneg fun j => by unfold addend; split <;> simp [hn]
  · exact hasSum_le (fun j => by unfold addend; split <;> simp [hn]) (addend_sum hp ω) hp

theorem law_prob (hp : HasSum p 1) : IsProbabilityMeasure (law p) :=
  (Measure.isProbabilityMeasure_map_iff (selected_meas hp).aemeasurable).mpr inferInstance

lemma one_flip (t u : ℝ) :
    (∫ b, phase (-addend t b) u ∂coin) = bit u t := by
  rw [coin,integral_bernoulliMeasure]
  simp only [addend, Bool.false_eq_true,ite_false,ite_true, neg_zero,
    show phase 0 u = 1 by simp [phase,wave], Complex.real_smul,bit]
  push_cast
  ring

lemma prefixLaw (p : ℕ → ℝ) (u : ℝ) (s : Finset ℕ) :
    (∫ ω, ∏ j ∈ s, phase (-addend (p j) (ω j)) u ∂toss) =
    ∏ j ∈ s, bit u (p j) := by
  let g (j : s) (b : Bool) := phase (-addend (p j) b) u
  let F (z : s → Bool) := ∏ j, g j (z j)
  have h : Measurable F := measurable_of_countable _
  have eq (ω : Sample) : (∏ j ∈ s, phase (-addend (p j) (ω j)) u) = F (s.restrict ω) :=
    (prod_coe_sort s (fun j => phase (-addend (p j) (ω j)) u)).symm
  simp_rw [eq]
  rw [← integral_map (show Measurable (s.restrict : Sample → (s → Bool)) by fun_prop).aemeasurable
    h.aestronglyMeasurable, toss, Measure.infinitePi_map_restrict]
  unfold F
  rw [integral_fintype_prod_eq_prod g]
  unfold g
  simp_rw [one_flip]
  exact prod_coe_sort s (fun j => bit u (p j))


lemma phase_sum (s : Finset ℕ) (f : ℕ → ℝ) (u : ℝ) :
    phase (-(∑ j ∈ s, f j)) u = ∏ j ∈ s, phase (-f j) u := by
  induction s using Finset.induction_on with
  | empty => simp [phase,wave]
  | @insert i s hi ih =>
    rw [sum_insert hi,prod_insert hi,← ih]
    unfold phase wave
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring

/-- Frequency in cycles, with the negative sign in the forward transform. -/
theorem spectrum (hp : HasSum p 1) (u : ℝ) :
    (∫ y, phase (-y) u ∂law p) = bits p u := by
  have hc : Continuous (fun y => phase (-y) u) := by unfold phase wave; fun_prop
  rw [law,integral_map (selected_meas hp).aemeasurable hc.aestronglyMeasurable]
  let X (N : ℕ) (ω : Sample) := ∑ j ∈ range N, addend (p j) (ω j)
  have hm (N : ℕ) : Measurable (X N) := Finset.measurable_sum _ fun i _ =>
    (measurable_of_countable (addend (p i))).comp (measurable_pi_apply i)
  have h : Tendsto (fun N => ∫ ω, phase (-X N ω) u ∂toss) atTop
      (𝓝 (∫ ω, phase (-selected p ω) u ∂toss)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => (1:ℝ))
      (fun N => (hc.measurable.comp (hm N)).aestronglyMeasurable) (integrable_const _)
      (fun _ => Eventually.of_forall fun _ => (wave_one _).le) ?_
    filter_upwards with ω
    exact (hc.tendsto _).comp (addend_sum hp ω).tendsto_sum_nat
  refine tendsto_nhds_unique h ((bits_limit hp u).congr' ?_)
  filter_upwards with N
  simp_rw [X,phase_sum]
  exact (prefixLaw p u _).symm

#print axioms spectrum

end DeltaLimit.Fair
