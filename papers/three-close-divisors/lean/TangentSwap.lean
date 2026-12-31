import TangentBounds
import Mathlib.MeasureTheory.Integral.Prod
namespace Tangent
open Real MeasureTheory Set Filter
noncomputable section

variable {f g : ℝ → ℝ} {r s : ℝ}

lemma prodInt (hf : Envelope r f) (hg : Envelope s g) (hs : r+s < 0) (a : ℝ) :
    IntegrableOn (fun y => f y * g y) (Ioi a) := (hf.mult hg).tail hs a

/-- Split the ordered integral at a different slot. Strict inequalities
in one order and non-strict inequalities in the other agree a.e. -/
theorem swap (hf : Envelope r f) (hg : Envelope s g)
    (neg : s < 0) (hs : r+s < 0) (a b : ℝ) :
    (∫ x in Ioi a, f x * after b g x) = ∫ y in Ioi b, before a f y * g y := by
  let k := fun x y => if x < y then f x*g y else 0
  have ek (x) : k x = (Ioi x).indicator (fun y => f x*g y) := by
    funext y
    simp only [k,indicator,mem_Ioi]
  have ex (x) : (∫ y in Ioi b, k x y) = f x*after b g x := by
    rw [ek,setIntegral_indicator measurableSet_Ioi,Ioi_inter_Ioi,integral_const_mul,after]
  have ey (y) : (∫ x in Ioi a, k x y) = before a f y*g y := by
    have d : (fun x => k x y) = (Iio y).indicator (fun x => f x*g y) := by
      funext x; simp only [k,indicator,mem_Iio]
    rw [d,setIntegral_indicator measurableSet_Iio,Ioi_inter_Iio,
      ← integral_Ioc_eq_integral_Ioo,integral_mul_const,before]
  have m : Measurable (Function.uncurry k) :=
    Measurable.ite (measurableSet_lt measurable_fst measurable_snd)
      ((hf.meas.comp measurable_fst).mul (hg.meas.comp measurable_snd)) measurable_const
  have i : Integrable (Function.uncurry k)
      ((volume.restrict (Ioi a)).prod (volume.restrict (Ioi b))) := by
    apply (integrable_prod_iff m.aestronglyMeasurable).mpr
    constructor
    · apply Eventually.of_forall
      intro x
      change Integrable (k x) _
      rw [ek]
      exact ((hg.tail neg b).const_mul (f x)).indicator measurableSet_Ioi
    have nk (x y) : ‖Function.uncurry k (x,y)‖ = k x y := by
      apply Real.norm_of_nonneg
      dsimp only [Function.uncurry,k]
      split
      exact mul_nonneg (hf.nn _) (hg.nn _)
      exact le_rfl
    simp_rw [nk,ex]
    exact prodInt hf (hg.right neg _) hs _
  have z := integral_integral_swap (f:=k) i
  simpa only [ex,ey] using z

/-- The density arriving from the left is the sum of the boundary
contribution and the remaining integral with one fewer past point. -/
theorem flux (hf : Envelope r f) (hg : Envelope s g)
    (pos : 0 < r) (neg : s < 0) (hs : r+s < 0) {a b c : ℝ} (ab : a ≤ b) (bc : b ≤ c) :
    before a f b * after c g b + (∫ x in Ioi b, f x * after c g x) =
      ∫ y in Ioi c, before a f y * g y := by
  rw [swap hf hg neg hs,after,max_eq_left bc,← integral_const_mul,← integral_add]
  · refine setIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
    rw [← add_mul,show before a f y = before a f b + before b f y from
      splitPrefix ab (bc.trans (le_of_lt hy)) hf.finite]
  · exact (hg.tail neg c).const_mul _
  · exact prodInt (hf.left pos _) hg hs _
end
end Tangent
#print axioms Tangent.swap
#print axioms Tangent.flux
