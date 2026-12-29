import StickProfile

/-! Conditioning on the first independent break gives the same recursion
as in the arithmetic calculation. -/
open Filter Topology MeasureTheory
open scoped unitInterval
noncomputable section
namespace StickFour
open PrimeLogs

def moments (J : List ℕ) : ℝ := ∫ ω, mark (power ω) J ∂sticks

lemma moments_empty : moments [] = 1 := by simp [moments]

lemma moments_reverse (J : List ℕ) : moments J.reverse = moments J := by
  simp only [moments,mark,List.map_reverse,List.prod_reverse]

def factor (k d : ℕ) (v : I) : ℝ := (v:ℝ)^k * (1-(v:ℝ))^d

lemma factor_meas (k d : ℕ) : Measurable (factor k d) := by unfold factor; fun_prop

lemma factor_unit (k d : ℕ) (v : I) : factor k d v ∈ Set.Icc (0:ℝ) 1 := by
  have h : 0 ≤ 1-(v:ℝ) := sub_nonneg.mpr v.2.2
  exact in_unit_mul ⟨pow_nonneg v.2.1 _,pow_le_one₀ v.2.1 v.2.2⟩
    ⟨pow_nonneg h _,pow_le_one₀ h (sub_le_self _ v.2.1)⟩

def partialMark (k : ℕ) (J R : List ℕ) (ω : Path) : ℝ :=
  factor k R.sum (ω 0) * mark (power (rest ω)) R * mark (power ω) J

lemma partial_integrable (k : ℕ) {J R : List ℕ} (hJ : Positive J) (hR : Positive R) :
    Integrable (partialMark k J R) sticks := by
  apply unit_integrable
  · exact (((factor_meas _ _).comp (show Measurable (fun ω : Path => ω 0) from
      measurable_pi_apply _)).mul ((mark_meas R).comp meas_rest)).mul (mark_meas J)
  exact fun ω => in_unit_mul (in_unit_mul (factor_unit _ _ _) (mark_unit hR _)) (mark_unit hJ ω)

lemma partial_step (k : ℕ) {j : ℕ} (hj : 1 ≤ j) (J R : List ℕ) :
    partialMark k (j::J) R = fun ω =>
      partialMark (k+j) J R ω + partialMark k J (j::R) ω := by
  funext ω
  unfold partialMark factor
  rw [mark_cons,mark_cons,power_split ω hj,List.sum_cons,pow_add,pow_add]
  ring

theorem partial_integral (k : ℕ) {J R : List ℕ} (hJ : Positive J) (hR : Positive R) :
    (∫ ω, partialMark k J R ω ∂sticks) = 4 * splits (rate moments) k J R := by
  induction J generalizing k R with
  | nil =>
    simp only [partialMark,mark_nil,mul_one,splits,rate]
    rw [peel (factor k R.sum) (fun x => mark (power x) R) (factor_meas _ _) (mark_meas _)]
    unfold factor moments
    rw [law_moment]
    ring
  | cons j J ih =>
    obtain ⟨hj,hJ⟩ := positive_cons.mp hJ
    have h' := positive_cons.mpr (show 1 ≤ j ∧ Positive R from ⟨hj,hR⟩)
    rw [partial_step k hj,integral_add (partial_integrable _ hJ hR)
      (partial_integrable _ hJ h'),ih _ hJ hR,ih _ hJ h',splits,mul_add]

theorem moments_fixed {J : List ℕ} (hJ : Positive J) :
    moments J = 4 * splits (rate moments) 0 J [] := by
  simpa only [moments,partialMark,factor,List.sum_nil,mark_nil,pow_zero,mul_one,one_mul]
    using partial_integral 0 hJ (R:=[]) (by simp [Positive])

#print axioms partial_integral
#print axioms moments_fixed

end StickFour
