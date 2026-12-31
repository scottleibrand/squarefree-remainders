import Picone
import Mathlib.MeasureTheory.Integral.Prod
open MeasureTheory Real
namespace NoGap
theorem riccati {φ ψ : ℝ → ℝ} {α β : ℝ}
    (pos : ∀ y > 0, 0 < φ y)
    (first : ∀ y > 0, HasDerivAt φ (ψ y) y)
    (second : ∀ y > 0, HasDerivAt ψ ((α*y-β)*φ y) y)
    (y : ℝ) (hy : 0 < y) :
    HasDerivAt (fun x => ψ x / φ x) (α*y - β - (ψ y / φ y)^2) y := by
  have hf := (pos y hy).ne'
  convert (second y hy).div (first y hy) hf using 1
  · field_simp

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
def jump (Z : Ω → ℝ) (p : Ω × Ω) := |Z p.1-Z p.2|

theorem variance {Z : Ω → ℝ} (hz : Integrable Z μ)
    (h2 : Integrable (fun x => Z x ^ 2) μ) (center : (∫ x, Z x ∂μ) = 0)
    (pair : Integrable (fun p => jump Z p ^ 2) (μ.prod μ)) :
    (∫ p, jump Z p ^ 2 ∂μ.prod μ) = 2*(∫ x, Z x ^ 2 ∂μ) := by
  rw [integral_prod _ pair]
  have row (x : Ω) : (∫ y, jump Z (x,y) ^ 2 ∂μ) =
      Z x ^ 2 + ∫ y, Z y ^ 2 ∂μ := by
    have e : (fun y => jump Z (x,y) ^ 2) =
        fun y => (Z x ^ 2 + Z y ^ 2) - (2*Z x)*Z y := by
      funext y
      simp only [jump,sq_abs]
      ring
    have i : Integrable (fun y => Z x ^ 2 + Z y ^ 2) μ := (integrable_const _).add h2
    rw [e, integral_sub i (hz.const_mul _), integral_add (integrable_const _) h2,
      integral_const_mul,center]
    simp
  simp_rw [row]
  rw [integral_add h2 (integrable_const _)]
  simp [two_mul]

theorem cubicMoment {Z : Ω → ℝ} (h3 : Integrable (fun x => |Z x| ^ 3) μ)
    (pair : Integrable (fun p => jump Z p ^ 3) (μ.prod μ)) :
    (∫ p, jump Z p ^ 3 ∂μ.prod μ) ≤ 8*(∫ x, |Z x| ^ 3 ∂μ) := by
  let f := fun x => |Z x| ^ 3
  have a : Integrable (fun p : Ω × Ω => f p.1) (μ.prod μ) := h3.comp_fst μ
  have b : Integrable (fun p : Ω × Ω => f p.2) (μ.prod μ) := h3.comp_snd μ
  have c : Integrable (fun p : Ω × Ω => f p.1 + f p.2) (μ.prod μ) := a.add b
  have h : (∫ p, jump Z p ^ 3 ∂μ.prod μ) ≤
      ∫ p : Ω × Ω, 4*(f p.1 + f p.2) ∂μ.prod μ := by
    apply integral_mono pair (c.const_mul _)
    intro p
    change |Z p.1-Z p.2|^3 ≤ 4*(|Z p.1|^3+|Z p.2|^3)
    refine (pow_le_pow_left₀ (abs_nonneg _) (abs_sub _ _) 3).trans ?_
    linarith only [mul_nonneg (add_nonneg (abs_nonneg (Z p.1)) (abs_nonneg (Z p.2)))
      (sq_nonneg (|Z p.1|-|Z p.2|))]
  rw [integral_const_mul, integral_add a b, integral_fun_fst, integral_fun_snd] at h
  simp [f] at h
  linarith

#print axioms riccati
#print axioms variance
#print axioms cubicMoment

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

-- The spatial measure may be Lebesgue or counting on the embedded lattice.
noncomputable def diffEnergy (ρ : Measure ℝ) (F : ℝ → ℝ) (h : ℝ) :=
  ∫ x, (F (x-h)-F x)^2 ∂ρ

theorem walkStep {ρ : Measure ℝ} {F φ ψ : ℝ → ℝ} {Z : Ω → ℝ} {f : Ω → E}
    {α β r a L M N G : ℝ}
    (ha : 0 ≤ α) (hr : 0 ≤ r) (root : β/6 = r^2)
    (pos : ∀ y > 0, 0 < φ y)
    (first : ∀ y > 0, HasDerivAt φ (ψ y) y)
    (second : ∀ y > 0, HasDerivAt ψ ((α*y-β)*φ y) y)
    (zero : ∀ x < 0, F x = 0)
    (mass : Integrable (fun x => F x ^ 2) ρ)
    (moment : Integrable (fun x => x * F x ^ 2) ρ)
    (l : (∫ x, F x ^ 2 ∂ρ) = L) (m : (∫ x, x * F x ^ 2 ∂ρ) = M)
    (hz : Integrable Z μ) (h2 : Integrable (fun x => Z x ^ 2) μ)
    (h3 : Integrable (fun x => |Z x| ^ 3) μ)
    (center : (∫ x, Z x ∂μ) = 0) (var : (∫ x, Z x ^ 2 ∂μ) = a)
    (j2 : Integrable (fun p => jump Z p ^ 2) (μ.prod μ))
    (j3 : Integrable (fun p => jump Z p ^ 3) (μ.prod μ))
    (shift : ∀ p, MeasurePreserving (fun x => x-jump Z p) ρ ρ)
    (flux : ∀ h > 0, Integrable (fun x => h*(ψ (x+2*h)/φ (x+2*h))*F x^2) ρ)
    (energy : ∀ p, Integrable (fun x => (F (x-jump Z p)-F x)^2) ρ)
    (hq : Integrable (fun p => diffEnergy ρ F (jump Z p)) (μ.prod μ))
    (hf : Integrable f μ) (isom : ∀ x, ‖f x‖^2 = L)
    (translate : ∀ p, diffEnergy ρ F (jump Z p) = ‖f p.1-f p.2‖^2)
    (restriction : G ≤ ‖∫ x, f x ∂μ‖^2) (potential : L + a*α*M ≤ N)
    (lower : G ≤ L) :
    (1+a*β)*G ≤ N + ((3*α+β*r)*L)*(8*(∫ x, |Z x|^3 ∂μ))/2 := by
  have hl : 0 ≤ L := l ▸ integral_nonneg (fun x => sq_nonneg (F x))
  have hm : 0 ≤ M := by
    rw [← m]
    apply integral_nonneg
    intro x
    by_cases h : 0 ≤ x
    · exact mul_nonneg h (sq_nonneg _)
    · simp [zero x (lt_of_not_ge h)]
  have av : 0 ≤ a := var ▸ integral_nonneg (fun x => sq_nonneg (Z x))
  have hb : 0 ≤ β := by linarith [sq_nonneg r]
  have law : (∫ p, diffEnergy ρ F (jump Z p) ∂μ.prod μ) =
      ∫ x, ∫ y, ‖f x - f y‖ ^ 2 ∂μ ∂μ := by
    rw [integral_prod _ hq]
    simp_rw [translate]
  refine charged hf isom restriction potential lower (mul_nonneg av hb) law j2 j3 hq
    ((variance hz h2 center j2).trans (by rw [var])) (cubicMoment h3 j3)
    (by positivity) (r := β*L-α*M) (by ring) ?_
  intro p
  have hp : 0 ≤ jump Z p := abs_nonneg _
  rcases hp.eq_or_lt with eq | lt
  · simp [← eq,diffEnergy]
  have q := slice (F := F) (w := fun y => ψ y / φ y) (riccati pos first second)
    ha lt zero (shift p) mass moment (flux _ lt) (energy p)
  rw [l,m] at q
  exact cubic hl hm hp ha hr root q

#print axioms walkStep
end NoGap

namespace NoGap
-- k = twice the normalization exponent, c bounds the relative cubic loss.
theorem normalized {k G c N : ℝ} (hk : 0 ≤ k) (hg : 0 ≤ G) (hn : 0 ≤ N)
    (h : (1+k)*G ≤ N + c*N) :
    exp k * G ≤ exp (k^2+c) * N := by
  have hp : 0 < 1+k := by linarith
  have logb : k-k^2 ≤ log (1+k) := by
    refine le_trans ?_ (one_sub_inv_le_log_of_pos hp)
    rw [le_sub_comm, inv_le_iff_one_le_mul₀ hp]
    linarith [mul_nonneg hk (sq_nonneg k)]
  have e : exp (k-k^2) ≤ 1+k := by
    simpa [exp_log hp] using exp_le_exp.mpr logb
  have g : exp (k-k^2)*G ≤ exp c*N := by
    linarith only [mul_le_mul_of_nonneg_right e hg,h,
      mul_le_mul_of_nonneg_right (add_one_le_exp c) hn]
  have z := mul_le_mul_of_nonneg_left g (exp_pos (k^2)).le
  rwa [← mul_assoc, ← mul_assoc, ← exp_add, ← exp_add, add_sub_cancel] at z

#print axioms normalized
end NoGap
