import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
open MeasureTheory Real
open scoped RealInnerProductSpace
namespace NoGap
variable {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

theorem affine [IsProbabilityMeasure μ] {f : Ω → E} (hf : Integrable f μ)
    (v : E) (b : ℝ) :
    (∫ x, b - 2 * ⟪v, f x⟫ ∂μ) = b - 2 * ⟪v, ∫ x, f x ∂μ⟫ := by
  have hi : Integrable (fun x => ⟪v, f x⟫) μ :=
    (innerSL ℝ v).integrable_comp hf
  have he : (∫ x, ⟪v, f x⟫ ∂μ) = ⟪v, ∫ x, f x ∂μ⟫ :=
    (innerSL ℝ v).integral_comp_comm hf
  rw [integral_sub (integrable_const _) (hi.const_mul _), integral_const_mul, he]
  simp

theorem difference [IsProbabilityMeasure μ] {f : Ω → E} (hf : Integrable f μ)
    {L : ℝ} (h : ∀ x, ‖f x‖ ^ 2 = L) :
    (∫ x, ∫ y, ‖f x - f y‖ ^ 2 ∂μ ∂μ) = 2 * (L - ‖∫ x, f x ∂μ‖ ^ 2) := by
  have row (x : Ω) : (∫ y, ‖f x - f y‖ ^ 2 ∂μ) =
      L + L - 2 * ⟪∫ y, f y ∂μ, f x⟫ := by
    rw [real_inner_comm, ← affine hf (f x) (L + L)]
    apply integral_congr_ae
    filter_upwards with y
    rw [norm_sub_sq_real, h, h]
    ring
  simp_rw [row]
  rw [affine hf, real_inner_self_eq_norm_sq]
  ring

theorem average {h Q : Ω → ℝ} {a B r s : ℝ}
    (h2 : Integrable (fun x => h x ^ 2) μ)
    (h3 : Integrable (fun x => h x ^ 3) μ) (hq : Integrable Q μ)
    (second : (∫ x, h x ^ 2 ∂μ) = 2*a)
    (third : (∫ x, h x ^ 3 ∂μ) ≤ B) (hs : 0 ≤ s)
    (slice : ∀ x, r * h x ^ 2 - s * h x ^ 3 ≤ Q x) :
    r * (2*a) - s * B ≤ ∫ x, Q x ∂μ := by
  have t := integral_mono ((h2.const_mul r).sub (h3.const_mul s)) hq slice
  change (∫ x, r * h x ^ 2 - s * h x ^ 3 ∂μ) ≤ _ at t
  rw [integral_sub (h2.const_mul r) (h3.const_mul s), integral_const_mul,
    integral_const_mul, second] at t
  exact le_trans (sub_le_sub_left (mul_le_mul_of_nonneg_left third hs) _) t

#print axioms difference
#print axioms average

-- The law of the distance may have atoms, including at zero.
theorem charged [IsProbabilityMeasure μ] {f : Ω → E} (hf : Integrable f μ)
    {L N G V k B s : ℝ} (h : ∀ x, ‖f x‖ ^ 2 = L)
    (restriction : G ≤ ‖∫ x, f x ∂μ‖ ^ 2) (potential : L + V ≤ N)
    (lower : G ≤ L) (hl : 0 ≤ k)
    {Δ : Type*} [MeasurableSpace Δ] {ν : Measure Δ}
    {D Q : Δ → ℝ} {a r : ℝ}
    (law : (∫ x, Q x ∂ν) = ∫ x, ∫ y, ‖f x - f y‖ ^ 2 ∂μ ∂μ)
    (h2 : Integrable (fun x => D x ^ 2) ν)
    (h3 : Integrable (fun x => D x ^ 3) ν) (hq : Integrable Q ν)
    (second : (∫ x, D x ^ 2 ∂ν) = 2*a)
    (third : (∫ x, D x ^ 3 ∂ν) ≤ B) (hs : 0 ≤ s)
    (coeff : r*a = k*L - V)
    (slice : ∀ x, r * D x ^ 2 - s * D x ^ 3 ≤ Q x) :
    (1 + k)*G ≤ N + s*B/2 := by
  have t := average h2 h3 hq second third hs slice
  rw [law, difference hf h] at t
  linarith [mul_le_mul_of_nonneg_left lower hl]

#print axioms charged

-- Variable relative error budget. u denotes the norm and p the projection.
theorem retain {δ : ℝ} (h : 0 ≤ δ) (h' : δ ≤ 1/2) :
    exp (-2 * δ) ≤ 1 - δ := by
  rw [neg_mul, exp_neg, inv_le_iff_one_le_mul₀ (exp_pos _)]
  have t := mul_le_mul_of_nonneg_right (add_one_le_exp (2*δ))
    (show 0 ≤ 1-δ by linarith)
  nlinarith

theorem blocks (p u b : ℕ → ℝ) (n : ℕ) {η : ℝ} (he : 0 < η)
    (start : η * u 0 ≤ 4 * p 0) (pos : ∀ i, 0 ≤ u i)
    (cost : ∀ i < n, 0 ≤ b (i+1) - b i ∧ b (i+1) - b i ≤ 1/2)
    (drop : ∀ i < n, p i - (b (i+1) - b i) * (η * u i) / 4 ≤ p (i+1))
    (growth : ∀ i < n, u (i+1) ≤ 2 * u i)
    (small : ∀ i < n, p i ≤ η * u i → 2 * u (i+1) ≤ u i) :
    η * u n ≤ 4 * p n ∧ exp (-2 * (b n - b 0)) * p 0 ≤ p n := by
  induction n with
  | zero => simp [start]
  | succ n ih =>
    obtain ⟨ratio, bound⟩ := ih (fun i h => cost i (Nat.lt_succ_of_lt h))
      (fun i h => drop i (Nat.lt_succ_of_lt h))
      (fun i h => growth i (Nat.lt_succ_of_lt h))
      (fun i h => small i (Nat.lt_succ_of_lt h))
    have hu := mul_nonneg he.le (pos n)
    have hp : 0 ≤ p n := by linarith
    obtain ⟨c,d⟩ := cost n (Nat.lt_succ_self n)
    have r : (1 - (b (n+1) - b n)) * p n ≤ p (n+1) := by
      linarith [drop n (Nat.lt_succ_self n), mul_le_mul_of_nonneg_left ratio c]
    constructor
    · have half := mul_le_mul_of_nonneg_right d hp
      by_cases a : p n ≤ η * u n
      · linarith [mul_le_mul_of_nonneg_left (small n (Nat.lt_succ_self n) a) he.le]
      · linarith [mul_le_mul_of_nonneg_left (growth n (Nat.lt_succ_self n)) he.le]
    · rw [show -2 * (b (n+1) - b 0) =
          -2 * (b (n+1) - b n) + -2 * (b n - b 0) by ring, exp_add, mul_assoc]
      exact (mul_le_mul_of_nonneg_left bound (exp_pos _).le).trans
        ((mul_le_mul_of_nonneg_right (retain c d) hp).trans r)

#print axioms retain
#print axioms blocks

-- One killed step, with zero-extension written into the integrand.
noncomputable def cell (u : ℝ → ℝ) (d y : ℝ) : ℝ :=
  if 0 ≤ y then exp (-d*y) * u y else 0

theorem shift (Z : Ω → ℝ) (u : ℝ → ℝ) (A d x s : ℝ)
    (nonneg : ∀ y, 0 ≤ y → 0 ≤ u y) (hs : 0 ≤ s)
    (ordered : ∀ y, 0 ≤ y → exp (-A*s) * u y ≤ u (y+s))
    (h0 : Integrable (fun z => cell u d (x + Z z)) μ)
    (h1 : Integrable (fun z => cell u d (x+s + Z z)) μ) :
    exp (-(A+d)*s) * (∫ z, cell u d (x + Z z) ∂μ) ≤
      ∫ z, cell u d (x+s + Z z) ∂μ := by
  rw [← integral_const_mul]
  apply integral_mono (h0.const_mul _) h1
  intro z
  change exp _ * cell u d (x + Z z) ≤ cell u d (x+s + Z z)
  rw [add_right_comm x s (Z z)]
  unfold cell
  by_cases hy : 0 ≤ x + Z z
  · rw [ite_eq_left hy, ite_eq_left (add_nonneg hy hs), ← mul_assoc, ← exp_add,
        show -(A+d)*s + -d*(x+Z z) = -d*(x+Z z+s) + -A*s by ring,
        exp_add, mul_assoc]
    exact mul_le_mul_of_nonneg_left (ordered _ hy) (exp_pos _).le
  · rw [ite_eq_right hy, mul_zero]
    split
    · exact mul_nonneg (exp_pos _).le (nonneg _ (by assumption))
    · exact le_rfl

-- Schur on an arbitrary family of finite row measures with column domination.
theorem schur {X : Type*} [MeasurableSpace X] {ρ : Measure X}
    (R : X → Measure Ω) [∀ x, IsFiniteMeasure (R x)] (u : Ω → ℝ) (b : ℝ) (hb : 0 ≤ b)
    (rows : ∀ x, (R x).real Set.univ ≤ b)
    (hi : ∀ x, Integrable u (R x))
    (sq : ∀ x, Integrable (fun y => u y ^ 2) (R x))
    (out : Integrable (fun x => (∫ y, u y ∂R x)^2) ρ)
    (mass : Integrable (fun x => ∫ y, u y ^ 2 ∂R x) ρ)
    (col : (∫ x, ∫ y, u y ^ 2 ∂R x ∂ρ) ≤ ∫ y, u y ^ 2 ∂μ) :
    (∫ x, (∫ y, u y ∂R x)^2 ∂ρ) ≤ b * (∫ y, u y ^ 2 ∂μ) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left col hb)
    rw [← integral_const_mul]
    apply integral_mono out (mass.const_mul b)
    intro x
    let t := ∫ y, u y ∂R x
    let m := (R x).real Set.univ
    let q := ∫ y, u y ^ 2 ∂R x
    change t^2 ≤ b*q
    have hq : 0 ≤ q := integral_nonneg fun _ => sq_nonneg _
    by_cases hm : m = 0
    · have hz : R x = 0 := by
        apply Measure.measure_univ_eq_zero.mp
        exact (ENNReal.toReal_eq_zero_iff _).mp hm |>.resolve_right (measure_ne_top _ _)
      simp [t, q, hz]
    have hp : 0 < m := lt_of_le_of_ne measureReal_nonneg (Ne.symm hm)
    have a : 0 ≤ ∫ y, m^2 * u y ^ 2 - (2*m*t) * u y + t^2 ∂R x := by
      apply integral_nonneg
      intro y
      change 0 ≤ m^2 * u y ^ 2 - (2*m*t) * u y + t^2
      nlinarith [sq_nonneg (m*u y - t)]
    have hi1 : Integrable (fun y => m^2 * u y ^ 2 - (2*m*t) * u y) (R x) :=
      ((sq x).const_mul _).sub ((hi x).const_mul _)
    rw [integral_add hi1 (integrable_const _),
        integral_sub ((sq x).const_mul _) ((hi x).const_mul _), integral_const_mul,
        integral_const_mul, integral_const, smul_eq_mul] at a
    change 0 ≤ m^2*q - 2*m*t*t + m*t^2 at a
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (rows x) hq)
    apply le_of_mul_le_mul_left _ hp
    change m * t^2 ≤ m * (m*q)
    linarith

#print axioms shift
#print axioms schur
end NoGap

namespace NoGap
open Real
-- b is a growing bound for the negative logarithm of the ratio.
theorem barrier (p u b c : ℕ → ℝ) (n : ℕ) {η : ℝ}
    (start : exp (-b 0) * u 0 ≤ p 0)
    (base : ∀ i, 4 * exp (-b i) ≤ η)
    (budget : ∀ i < n, b i + c i ≤ b (i+1))
    (pos : ∀ i, 0 ≤ u i)
    (growth : ∀ i < n, u (i+1) ≤ 2 * u i)
    (small : ∀ i < n, p i ≤ η * u i → 2 * u (i+1) ≤ u i)
    (drop : ∀ i < n, exp (-b i) * u i ≤ p i →
       exp (-c i) * p i ≤ 2 * p (i+1)) :
    exp (-b n) * u n ≤ p n := by
  induction n with
  | zero => exact start
  | succ n ih =>
    have hn := Nat.lt_succ_self n
    have r := ih (fun i h => budget i (Nat.lt_succ_of_lt h))
      (fun i h => growth i (Nat.lt_succ_of_lt h))
      (fun i h => small i (Nat.lt_succ_of_lt h))
      (fun i h => drop i (Nat.lt_succ_of_lt h))
    have t : 2 * (exp (-b n) * u (n+1)) ≤ p n := by
      by_cases h : p n ≤ η * u n
      · linarith [mul_le_mul_of_nonneg_left (small n hn h) (exp_pos (-b n)).le]
      · linarith [mul_le_mul_of_nonneg_left (growth n hn) (exp_pos (-b n)).le,
          mul_le_mul_of_nonneg_right (base n) (pos n)]
    have e : exp (-b (n+1)) ≤ exp (-c n) * exp (-b n) := by
      rw [← exp_add, exp_le_exp]
      linarith [budget n hn]
    linarith [mul_le_mul_of_nonneg_right e (pos (n+1)),
      mul_le_mul_of_nonneg_left t (exp_pos (-c n)).le, drop n hn r]

#print axioms barrier
end NoGap

namespace NoGap
open Real
-- q is log of a fixed norm envelope divided by projection.
-- A parameter change acts first, then a one-step Taylor loss.
theorem logBudget (q v t : ℕ → ℝ) (n : ℕ) {B : ℝ}
    (start : q 0 ≤ B)
    (step : ∀ i < n, q i ≤ exp (v i - v 0) * (B + (t i - t 0)) →
      q (i+1) ≤ exp (v (i+1) - v i) * q i + (t (i+1) - t i))
    (hv : ∀ i < n, v 0 ≤ v (i+1))
    (ht : ∀ i < n, t i ≤ t (i+1)) :
    q n ≤ exp (v n - v 0) * (B + (t n - t 0)) := by
  induction n with
  | zero => simpa using start
  | succ n ih =>
    have hn := Nat.lt_succ_self n
    have r := ih (fun i h => step i (Nat.lt_succ_of_lt h))
      (fun i h => hv i (Nat.lt_succ_of_lt h))
      (fun i h => ht i (Nat.lt_succ_of_lt h))
    have a := mul_le_mul_of_nonneg_left r (exp_pos (v (n+1) - v n)).le
    rw [← mul_assoc, ← exp_add, sub_add_sub_cancel] at a
    have b := mul_le_mul_of_nonneg_right
      (one_le_exp_iff.mpr (sub_nonneg.mpr (hv n hn))) (sub_nonneg.mpr (ht n hn))
    linarith [step n hn r]

#print axioms logBudget
end NoGap
