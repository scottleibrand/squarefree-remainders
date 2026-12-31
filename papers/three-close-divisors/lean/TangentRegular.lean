import TangentSquare
namespace Tangent
open Real MeasureTheory Set Filter
noncomputable section
variable {v η : ℝ} {V : ℝ → ℝ} {b : Wall}

lemma squareMeas (h : EndLaw v η V) (b : Wall) (n : ℕ) :
    Measurable (fun p : ℝ × ℝ => square b V η n p.1 p.2) := by
  induction n generalizing b with
  | zero => exact (measurable_fst.pow_const (2:ℕ)).mul (h.env.meas.comp measurable_snd)
  | succ n ih =>
    let g (p : (ℝ × ℝ) × ℝ) := square (slide b 1) V η n (p.1.1+stamp b (8*η) 0 p.2) p.2
    let E := {p : (ℝ × ℝ) × ℝ | max (b 0) p.1.2 < p.2}
    have H : Measurable g := (ih (slide b 1)).comp
      (show Measurable (fun p : (ℝ × ℝ) × ℝ =>
        (p.1.1 + stamp b (8*η) 0 p.2,p.2)) by unfold stamp weight;fun_prop)
    have G : MeasurableSet E := measurableSet_lt (by fun_prop) measurable_snd
    have L : Measurable (fun p : ℝ × ℝ => ∫ y : ℝ, E.indicator g (p,y)) :=
      (H.indicator G).stronglyMeasurable.integral_prod_right'.measurable
    convert L using 1
    funext p
    rw [square,after,← integral_indicator measurableSet_Ioi]
    rfl

/-- The square bound concerns honest finite integrals at every layer. -/
theorem squareInt (h : EndLaw v η V) (b : Wall) (n : ℕ) {A : ℝ} (pos : 0 ≤ A) (a : ℝ) :
    IntegrableOn (fun y => square (slide b 1) V η n (A+stamp b (8*η) 0 y) y) (Ioi a) := by
  have H : Measurable (fun y => square (slide b 1) V η n (A+stamp b (8*η) 0 y) y) :=
    (squareMeas h (slide b 1) n).comp
      (show Measurable (fun y => (A + stamp b (8*η) 0 y,y)) by unfold stamp weight;fun_prop)
  refine ((nextEnv h b n pos).tail h.down a).mono' H.aestronglyMeasurable (Eventually.of_forall fun y => ?_)
  rw [norm_of_nonneg (squareNN h _ _ _ _)]
  exact (squareControl h _ n (add_nonneg pos (exp_pos _).le) y).trans (controlAt h b n pos y)
end
end Tangent
#print axioms Tangent.squareMeas
#print axioms Tangent.squareInt
