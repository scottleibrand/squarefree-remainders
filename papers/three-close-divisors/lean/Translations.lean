import WalkStep
import Mathlib.MeasureTheory.Function.L2Space
open MeasureTheory Real Set
namespace NoGap
variable {ρ : Measure ℝ}

theorem translateMass (F : ℝ → ℝ) {z : ℝ}
    (pres : MeasurePreserving (fun x => x+z) ρ ρ) :
    (∫ x, F (x+z)^2 ∂ρ) = ∫ x, F x^2 ∂ρ :=
  pres.integral_comp (Homeomorph.addRight z).measurableEmbedding (fun x => F x^2)

theorem translateDiff (F : ℝ → ℝ) {z w : ℝ}
    (pz : MeasurePreserving (fun x => x+z) ρ ρ)
    (pw : MeasurePreserving (fun x => x+w) ρ ρ) :
    (∫ x, (F (x+z)-F (x+w))^2 ∂ρ) = diffEnergy ρ F |z-w| := by
  unfold diffEnergy
  rcases le_total z w with a|a
  · rw [abs_of_nonpos (sub_nonpos.mpr a)]
    have t := pw.integral_comp (Homeomorph.addRight w).measurableEmbedding
      (fun x => (F (x- -(z-w))-F x)^2)
    simp only [show ∀ x : ℝ, x+w- -(z-w) = x+z from fun x => by ring] at t
    exact t
  · rw [abs_of_nonneg (sub_nonneg.mpr a)]
    have t := pz.integral_comp (Homeomorph.addRight z).measurableEmbedding
      (fun x => (F (x-(z-w))-F x)^2)
    simp only [show ∀ x : ℝ, x+z-(z-w) = x+w from fun x => by ring] at t
    refine le_antisymm ?_ ?_ <;> rw [← t] <;> apply le_of_eq <;> apply integral_congr_ae <;>
      filter_upwards with x <;> ring

-- u is zero-extended and the charge is evaluated at the arrival coordinate.
theorem potential {u F : ℝ → ℝ} {a α : ℝ}
    (eq : ∀ x, F x = exp (-(a*α*x)/2) * u x)
    (i : Integrable (fun x => u x^2) ρ)
    (j : Integrable (fun x => F x^2) ρ)
    (k : Integrable (fun x => x * F x^2) ρ) :
    (∫ x, F x^2 ∂ρ) + a*α*(∫ x, x * F x^2 ∂ρ) ≤ ∫ x, u x^2 ∂ρ := by
  rw [← integral_const_mul, ← integral_add j (k.const_mul _)]
  apply integral_mono (j.add (k.const_mul _)) i
  intro x
  have e : exp (a*α*x) * F x^2 = u x^2 := by
    rw [eq, mul_pow, sq (exp _), ← mul_assoc, ← exp_add, ← exp_add,
      show a*α*x + (-(a*α*x)/2 + -(a*α*x)/2) = 0 by ring, exp_zero, one_mul]
  change F x^2 + a*α*(x * F x^2) ≤ u x^2
  linarith only [e,mul_le_mul_of_nonneg_right (add_one_le_exp (a*α*x)) (sq_nonneg (F x))]

#print axioms translateMass
#print axioms translateDiff
#print axioms potential
end NoGap

namespace NoGap
open scoped RealInnerProductSpace
variable {ρ : Measure ℝ} {F : ℝ → ℝ}

theorem normIntegral (v : Lp ℝ 2 ρ) : ‖v‖^2 = ∫ x, (v x)^2 ∂ρ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  simp [sq]

noncomputable def move (f : MemLp F 2 ρ) {z : ℝ}
    (p : MeasurePreserving (fun x => x+z) ρ ρ) : Lp ℝ 2 ρ :=
  (f.comp_measurePreserving p).toLp _

theorem moveNorm (f : MemLp F 2 ρ) {z : ℝ}
    (p : MeasurePreserving (fun x => x+z) ρ ρ) :
    ‖move f p‖^2 = ∫ x, F x^2 ∂ρ := by
  rw [normIntegral, ← translateMass F p]
  apply integral_congr_ae
  filter_upwards [(f.comp_measurePreserving p).coeFn_toLp] with x hx
  exact congrArg (fun a : ℝ => a^2) hx

theorem movePair (f : MemLp F 2 ρ) {z w : ℝ}
    (pz : MeasurePreserving (fun x => x+z) ρ ρ)
    (pw : MeasurePreserving (fun x => x+w) ρ ρ) :
    diffEnergy ρ F |z-w| = ‖move f pz - move f pw‖^2 := by
  rw [normIntegral, ← translateDiff F pz pw]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub (move f pz) (move f pw),
    (f.comp_measurePreserving pz).coeFn_toLp, (f.comp_measurePreserving pw).coeFn_toLp]
    with x hx hy hz
  rw [hx, Pi.sub_apply]
  unfold move
  rw [hy,hz]
  rfl

noncomputable def killedSq (v : Lp ℝ 2 ρ) := ∫ x in Ici (0:ℝ), (v x)^2 ∂ρ

theorem restrictNorm (v : Lp ℝ 2 ρ) : killedSq v ≤ ‖v‖^2 := by
  rw [normIntegral]
  exact setIntegral_le_integral (Lp.memLp v).integrable_sq
    (Filter.Eventually.of_forall (fun x => sq_nonneg _))

theorem averageNorm {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (Z : Ω → ℝ) (f : MemLp F 2 ρ) (p : ∀ z, MeasurePreserving (fun x => x+Z z) ρ ρ) :
    killedSq (∫ z, move f (p z) ∂μ) ≤ ∫ x, F x^2 ∂ρ := by
  refine (restrictNorm _).trans ?_
  have e : (∫ z, ‖move f (p z)‖ ∂μ) = √(∫ x, F x^2 ∂ρ) := by
    have a (z : Ω) : ‖move f (p z)‖ = √(∫ x, F x^2 ∂ρ) := by
      rw [← moveNorm f (p z), Real.sqrt_sq (norm_nonneg _)]
    simp [a]
  have h := norm_integral_le_integral_norm (μ := μ) (fun z => move f (p z))
  rw [e] at h
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans
    (le_of_eq (Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)))

#print axioms moveNorm
#print axioms movePair
#print axioms restrictNorm
#print axioms averageNorm
end NoGap

namespace NoGap
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

-- Squared L² estimate for the actual translated Bochner average with killing.
theorem killedStep {ρ : Measure ℝ} {F u φ ψ : ℝ → ℝ} {Z : Ω → ℝ}
    {α β r a : ℝ}
    (ha : 0 ≤ α) (hr : 0 ≤ r) (root : β/6 = r^2)
    (pos : ∀ y > 0, 0 < φ y)
    (first : ∀ y > 0, HasDerivAt φ (ψ y) y)
    (second : ∀ y > 0, HasDerivAt ψ ((α*y-β)*φ y) y)
    (zero : ∀ x < 0, F x = 0)
    (input : MemLp u 2 ρ) (f : MemLp F 2 ρ)
    (charge : ∀ x, F x = exp (-(a*α*x)/2) * u x)
    (moment : Integrable (fun x => x * F x ^ 2) ρ)
    (hz : Integrable Z μ) (h2 : Integrable (fun x => Z x ^ 2) μ)
    (h3 : Integrable (fun x => |Z x| ^ 3) μ)
    (center : (∫ x, Z x ∂μ) = 0) (var : (∫ x, Z x ^ 2 ∂μ) = a)
    (j2 : Integrable (fun p => jump Z p ^ 2) (μ.prod μ))
    (j3 : Integrable (fun p => jump Z p ^ 3) (μ.prod μ))
    (p : ∀ z, MeasurePreserving (fun x => x+Z z) ρ ρ)
    (shift : ∀ q, MeasurePreserving (fun x => x-jump Z q) ρ ρ)
    (flux : ∀ h > 0, Integrable (fun x => h*(ψ (x+2*h)/φ (x+2*h))*F x^2) ρ)
    (hq : Integrable (fun q => diffEnergy ρ F (jump Z q)) (μ.prod μ))
    (hf : Integrable (fun z => move f (p z)) μ) :
    (1+a*β)*killedSq (∫ z, move f (p z) ∂μ) ≤
      (∫ x, u x^2 ∂ρ) + ((3*α+β*r)*(∫ x, F x^2 ∂ρ))*(8*(∫ x, |Z x|^3 ∂μ))/2 := by
  exact walkStep ha hr root pos first second zero f.integrable_sq moment rfl rfl hz h2 h3
    center var j2 j3 shift flux
    (fun q => ((f.comp_measurePreserving (shift q)).sub f).integrable_sq)
    hq hf (fun z => moveNorm f (p z)) (fun q => movePair f (p q.1) (p q.2))
    (restrictNorm _) (potential charge input.integrable_sq f.integrable_sq moment)
    (averageNorm Z f p)

#print axioms killedStep
end NoGap
