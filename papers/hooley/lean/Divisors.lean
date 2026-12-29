import Inversion
import Kernel
import Mathlib.NumberTheory.Divisors

noncomputable section
open MeasureTheory Filter Topology
namespace DeltaLimit

def tau (n : ℕ) : ℝ := n.divisors.card
def delta (n : ℕ) (w : ℝ) : ℝ :=
  ⨆ a : ℝ, (↑(n.divisors.filter fun i : ℕ => Real.log i ∈ Set.Ioc a (a+w)).card : ℝ)
def cloud (n : ℕ) {L : ℝ} (h : 0 < L) : Cloud where
  ids := n.divisors
  x i := Real.log i
  mass := L / tau n
  hm := by unfold tau; positivity

lemma exact_peak (n : ℕ) {L : ℝ} (h : 0 < L) (w : ℝ) :
    (cloud n h).peak w = L / tau n * delta n w := by
  unfold delta Cloud.peak Cloud.count
  rw [Real.mul_iSup_of_nonneg (show 0 ≤ L / tau n by unfold tau; positivity)]
  simp only [cloud]
  congr 1
  funext a
  exact congrArg ((L / tau n) * ·) (Finset.sum_boole (R := ℝ) (fun i : ℕ => Real.log i ∈ Set.Ioc a (a+w)) n.divisors)

def phi (n : ℕ) (l u : ℝ) : ℂ :=
  ((↑((tau n)⁻¹) : ℂ) * ∑ i ∈ n.divisors, phase (-Real.log i*l) u)

lemma phi_unit (n l u) : ‖phi n l u‖ ≤ 1 := by
  unfold phi
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by unfold tau; positivity)]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by unfold tau; positivity)).trans ?_
  simp only [phase, wave_one, Finset.sum_const, nsmul_eq_mul, mul_one, tau]
  by_cases h : (n.divisors.card : ℝ) = 0
  · simp [h]
  rw [inv_mul_cancel₀ h]

structure Cut (d : ℝ) where
  J : ℝ → ℂ
  int : Integrable J
  ct : Continuous J
  one : J 0 = 1
  unit : ∀ u, ‖J u‖ ≤ 1
  B : ℝ
  pos : 0 < B
  support : ∀ u, B < |u| → J u = 0
  noise : Cloud.Noise (invert J)
  tail : 1-d ≤ ∫ z in Set.Icc (-d) d, invert J z

private lemma phase_id (y t l u : ℝ) :
    phase (y*l) u * phase (-t*l) u = phase (y-t) (u*l) := by
  unfold phase wave
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma smooth_formula {d L : ℝ} (A : Cut d) (h : 0 < L) (n : ℕ) (y : ℝ) :
    (cloud n h).smooth (invert A.J) y =
    invert (fun u => phi n L⁻¹ u * A.J (u*L⁻¹)) (y*L⁻¹) := by
  let f := fun (i : ℕ) (v : ℝ) => phase (y-Real.log i) v * A.J v
  have hi (i) : Integrable (f i) := phaseInt A.ct.measurable A.int.norm _
  have id : (fun u => phase (y*L⁻¹) u * (phi n L⁻¹ u * A.J (u*L⁻¹))) =
      fun u => (↑((tau n)⁻¹) : ℂ) * ∑ i ∈ n.divisors, f i (u*L⁻¹) := by
    funext u
    unfold phi
    rw [← mul_assoc, mul_left_comm, Finset.mul_sum, mul_assoc, Finset.sum_mul]
    simp only [phase_id, f]
  unfold Cloud.smooth invert
  rw [id, integral_const_mul, integral_finsetSum _ (fun i _ =>
    (hi i).comp_mul_right' (inv_ne_zero h.ne')), Complex.re_ofReal_mul, Complex.re_sum]
  simp only [cloud, Measure.integral_comp_mul_right, inv_inv, abs_of_pos h,
    Complex.real_smul, Complex.re_ofReal_mul]
  change L / tau n * (∑ i ∈ n.divisors, (∫ v, f i v).re) =
    (tau n)⁻¹ * ∑ i ∈ n.divisors, L*(∫ v, f i v).re
  rw [← Finset.mul_sum, div_eq_mul_inv, mul_assoc, mul_left_comm]

def weight (ρ : ℕ → ℝ) (n : ℕ) := ρ n * tau n ^ 2
def total (ρ : ℕ → ℝ) (x : ℕ) := ∑ n ∈ Finset.Icc 1 x, weight ρ n
def target (ρ : ℕ → ℝ) (x : ℕ) (w : ℝ) :=
  ∑ n ∈ Finset.Icc 1 x, ρ n * delta n w ^ 2

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
structure Tilt (μ : Measure Ω) (N : Ω → ℕ) (ρ : ℕ → ℝ) (x : ℕ) : Prop where
  pos : 0 < total ρ x
  meas : Measurable N
  finite : ∀ g : ℕ → ℝ, Integrable (fun ω => g (N ω)) μ
  expectation : ∀ g : ℕ → ℝ, (∫ ω, g (N ω) ∂μ) =
    (∑ n ∈ Finset.Icc 1 x, weight ρ n * g n) / total ρ x

theorem normalization {ρ : ℕ → ℝ} {x : ℕ} {N : Ω → ℕ} (t : Tilt μ N ρ x)
    (h : 0 < Real.log x) (w : ℝ) :
    total ρ x / (x * (Real.log x)^3) *
      second μ (fun ω => (cloud (N ω) h).peak w) =
    target ρ x w / (x * Real.log x) := by
  unfold second
  rw [t.expectation (fun n => (cloud n h).peak w ^ 2)]
  have id : (∑ n ∈ Finset.Icc 1 x, weight ρ n * (cloud n h).peak w ^ 2) =
      (Real.log x)^2 * target ρ x w := by
    unfold target
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hp : 0 < tau n := by
      unfold tau
      have := Finset.card_pos.mpr (show n.divisors.Nonempty from
        ⟨1, Nat.one_mem_divisors.mpr (by have := (Finset.mem_Icc.mp hn).1; omega)⟩)
      positivity
    rw [exact_peak]
    unfold weight
    field_simp
  rw [id]
  have ht := t.pos
  have hx : (x:ℝ) ≠ 0 := by
    intro he
    simp [he] at h
  field_simp
end DeltaLimit
