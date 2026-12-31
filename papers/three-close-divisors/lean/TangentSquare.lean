import TangentRecur
namespace Tangent
open Real MeasureTheory Set Filter
noncomputable section

variable {v η : ℝ} {V : ℝ → ℝ} {b : Wall}

lemma Envelope.scale {r c : ℝ} {f : ℝ → ℝ} (e : Envelope r f) (hc : 0 ≤ c) :
    Envelope r (fun x => c*f x) := by
  refine ⟨fun x => mul_nonneg hc (e.nn x),measurable_const.mul e.meas,fun a => ?_⟩
  obtain ⟨K,hK,h⟩ := e.bound a
  exact ⟨c*K,mul_nonneg hc hK,fun x hx => by
    rw [mul_assoc];exact mul_le_mul_of_nonneg_left (h x hx) hc⟩

lemma nextEnv (h : EndLaw v η V) (b : Wall) (n : ℕ) {A : ℝ} (pos : 0 ≤ A) :
    Envelope (-(v-η)) (nextCost b V η n A) := by
  have e := massEnv' h (slide b 1) n
  have r : 0 ≤ 4*η := mul_nonneg (by norm_num) h.pos
  have s : 0 ≤ 8*η := mul_nonneg (by norm_num) h.pos
  have k := singleEnv h (slide b 1) r n
  exact ((e.scale (sq_nonneg A)).add (((stampEnv r e b 0).add k).scale
    (show 0 ≤ 2*A+1 by positivity))).add (((stampEnv s k b 0).add
    (pairsEnv h (slide b 1) n)).scale (by norm_num : (0:ℝ) ≤ 2))

theorem controlStep (h : EndLaw v η V) (b : Wall) (n : ℕ) (A t : ℝ) :
    control b V η (n+1) A t = after (b 0) (nextCost b V η n A) t := by
  have e := massEnv' h (slide b 1) n
  have r : 0 ≤ 4*η := mul_nonneg (by norm_num) h.pos
  have s : 0 ≤ 8*η := mul_nonneg (by norm_num) h.pos
  have k := singleEnv h (slide b 1) r n
  let a := max (b 0) t
  have E := (e.tail h.down a).const_mul (A^2)
  have I := (((stampEnv r e b 0).add k).tail h.down a).const_mul (2*A+1)
  have K := (((stampEnv s k b 0).add (pairsEnv h (slide b 1) n)).tail h.down a).const_mul (2:ℝ)
  rw [control, massStep, singleStep, pairsStep]
  unfold after
  rw [← integral_const_mul,← integral_const_mul (2*A+1),← integral_const_mul (2:ℝ),
      ← integral_add E I]
  exact (integral_add (E.add I) K).symm

/-- Exact ordered-volume integral of the squared total visit score. -/
def square (b : Wall) (V : ℝ → ℝ) (η : ℝ) : ℕ → ℝ → ℝ → ℝ
  | 0,A,t => A^2 * V t
  | n+1,A,t => after (b 0) (fun y => square (slide b 1) V η n (A+stamp b (8*η) 0 y) y) t

lemma squareNN (h : EndLaw v η V) (b : Wall) (n : ℕ) (A t : ℝ) :
    0 ≤ square b V η n A t := by
  induction n generalizing b A t with
  | zero => exact mul_nonneg (sq_nonneg A) (h.nn t)
  | succ n ih =>
    rw [square,after]
    exact integral_nonneg (fun y => ih _ _ _)

theorem squareControl (h : EndLaw v η V) (b : Wall) (n : ℕ) {A : ℝ} (pos : 0 ≤ A) (t : ℝ) :
    square b V η n A t ≤ control b V η n A t := by
  induction n generalizing b A t with
  | zero => simp [square,control,mass,single,pairs,scan]
  | succ n ih =>
    rw [square,controlStep h]
    exact integral_mono_of_nonneg (Eventually.of_forall fun y => squareNN h _ _ _ _)
      ((nextEnv h b n pos).tail h.down _)
      (Eventually.of_forall fun y => (ih _ (add_nonneg pos (exp_pos _).le) y).trans
        (controlAt h b n pos y))

theorem squareBound (h : EndLaw v η V) (a : Barrier v η b) (n : ℕ) (t : ℝ) :
    square b V η n 1 t ≤ secondLoss η * (1+max 0 (t-b 0)) * mass b V n t := by
  refine (squareControl h b n zero_le_one t).trans ?_
  simpa [control,major,show (2:ℝ)+1=3 by norm_num] using majorBound h a n t

end
end Tangent
#print axioms Tangent.controlStep
#print axioms Tangent.squareBound
