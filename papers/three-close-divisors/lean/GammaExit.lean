import GammaUniform
namespace Tangent
open Real MeasureTheory Set
noncomputable section

variable {v s η : ℝ}

/-- Terminal reward on the last constrained slot after integrating out the free tail. -/
def tip (v s c x : ℝ) := exp (-v*x+s*(x-c))

lemma tipLaw (hs : 0 ≤ s) (g : s < v) (c : ℝ) : EndLaw v s (tip v s c) := by
  refine ⟨g,hs,fun _ => (exp_pos _).le,?_,?_⟩
  · intro x z hz
    unfold tip
    rw [←exp_add]
    exact exp_le_exp.mpr (by linarith only [mul_nonneg hs hz])
  intro x z _
  unfold tip
  rw [←exp_add]
  exact exp_le_exp.mpr (by linarith)

theorem shiftEnvelope (hs : 0 ≤ s) (he : 0 < η) (v T : ℝ) (Q : ℕ) {c x : ℝ} (h : c ≤ x) :
    tiltEnvelope v η s T x Q ≤ tiltEnvelope v η s T c Q * exp (s*(x-c)) := by
  unfold tiltEnvelope
  rw [mul_right_comm _ (4/η),mul_assoc _ _ (exp (s*(x-c))),←exp_add]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply exp_le_exp.mpr
  have k := abs_add_le (x+Q/v-T) (c-x)
  rw [abs_of_nonpos (sub_nonpos.mpr h), show x+Q/v-T+(c-x)=c+Q/v-T by ring] at k
  linarith only [mul_le_mul_of_nonneg_left k hs]

lemma tipBound (hv : 1/2 ≤ v) (v1 : v ≤ 1) (he : 0 < η) (g : η < v)
    (hs : 0 ≤ s) (sd : s ≤ 1/4) (hz : s ≤ η/2)
    (T : ℝ) {Q : ℕ} (hq : 0 < Q) {c x : ℝ} (h : c ≤ x) :
    free v η T Q x ≤ (tiltEnvelope v η s T c Q / v^Q) * tip v s c x := by
  have p : 0 < v := by linarith
  have r := (freeTilt hv v1 he g hs sd hz T x hq).trans (shiftEnvelope hs he v T Q h)
  apply (mul_le_mul_iff_right₀ (show 0 < v^Q * exp (v*x) by positivity)).mp
  refine r.trans_eq ?_
  rw [tip,exp_add,neg_mul,exp_neg]
  field_simp

/-- Only terminal values that are actually reachable need to compare. -/
lemma massOrder {u d : ℝ} {V W : ℝ → ℝ} (h : EndLaw v η V) (k : EndLaw u d W)
    (b : Wall) {C : ℝ} (n : ℕ) (x : ℝ)
    (le : ∀ y, (n=0 → y=x) → (0<n → b (n-1) ≤ y) → V y ≤ C*W y) :
    mass b V n x ≤ C * mass b W n x := by
  induction n generalizing b x with
  | zero => exact le x (fun _ => rfl) (by omega)
  | succ n ih =>
    rw [massStep,massStep,after,after,←integral_const_mul]
    refine setIntegral_mono_on ((massEnv' h _ _).tail h.down _)
      (((massEnv' k _ _).tail k.down _).const_mul C) measurableSet_Ioi fun y hy => ?_
    apply ih
    intro z a e
    apply le z (by omega)
    intro _
    cases n with
    | zero =>
      rw [a rfl]
      exact le_trans (le_max_left _ _) (le_of_lt hy)
    | succ n =>
      have f := e (by omega)
      simpa [slide,add_comm] using f
end
end Tangent
#print axioms Tangent.tipBound
#print axioms Tangent.massOrder
