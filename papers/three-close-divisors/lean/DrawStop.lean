import Draw
open MeasureTheory Real AiryClock PowerGate Filter
noncomputable section
namespace Draw
variable {σ : Type*} [MeasurableSpace σ] {w : ℝ} {P : Search σ}
structure Data (P : Search σ) (w : ℝ) where
  rule : Rule σ
  law : P.mark = rule.kernel
  ma : Measurable P.A
  mb : Measurable P.B
  pos : ∀ x, 0 ≤ P.A x
  mean : ∀ x s, 0 < s →
    (∫ y, value P y ∂P.mark x s) ≤ P.A x + P.B x * exp (-3*s) * (1+3/w)
  int : ∀ x s, 0 < s → Integrable (value P) (P.mark x s)

namespace Data
variable (D : Data P w) (G : ℕ → Gate w) (T : ℝ)
include D
lemma payMeas {f : ℝ → σ → ℝ} (hf : Measurable (Function.uncurry f)) (m i : ℕ) :
    Measurable (fun p : (ℝ × σ) × ℝ => pay G P T m i p.1.1 p.1.2 f p.2) := by
  have mg : Measurable (gap (G i).rate) := by unfold gap; fun_prop
  have ms := (G i).law.mono.measurable
  have mf := (acceptG_law G m (i+1)).mono.measurable
  have a := D.ma
  have b := D.mb
  have av := D.rule.average hf
  simp only [pay,future,D.law]
  apply Measurable.ite
  · exact measurableSet_lt (by fun_prop) measurable_snd
  · fun_prop
  · exact Measurable.mul (by fun_prop) av

lemma runMeas (e n i : ℕ) : Measurable (Function.uncurry (runG G P T e n i)) := by
  induction n generalizing i with
  | zero =>
    have a := D.ma
    have b := D.mb
    have g := (acceptG_law G e i).mono.measurable
    simp only [runG,value]
    fun_prop
  | succ n ih =>
    have r := D.payMeas G T (ih (i+1)) (e+n) i
    exact (r.stronglyMeasurable.integral_prod_right' (ν:=volume.restrict (Set.Ioi 0))).measurable

lemma nnV (x : σ) : 0 ≤ value P x := add_nonneg (D.pos x) (P.nonneg x)

lemma nnPay {f : ℝ → σ → ℝ} (hf : ∀ u y, 0 ≤ f u y) (m i : ℕ) (t : ℝ) (x : σ) (s : ℝ) :
    0 ≤ pay G P T m i t x f s := by
  unfold pay
  split
  · exact mul_nonneg (mul_nonneg (nn (G i).pos _) ((future_law G m i t).pos s))
      (add_nonneg (D.pos _) (mul_nonneg (P.nonneg _) (exp_pos _).le))
  · exact mul_nonneg (mul_nonneg (nn (G i).pos _) ((G i).law.pos _)) (integral_nonneg (hf _))

lemma nnRun (e n i : ℕ) (t : ℝ) (x : σ) : 0 ≤ runG G P T e n i t x := by
  induction n generalizing i t x with
  | zero => exact mul_nonneg ((acceptG_law G _ _).pos t) (D.nnV x)
  | succ n ih => exact integral_nonneg (D.nnPay G T (ih (i+1)) _ _ _ _)


lemma step (e n i : ℕ) (t : ℝ) (x : σ) (ht : t ≤ T)
    (ih : ∀ u, u ≤ T → ∀ y, runG G P T e n (i+1) u y ≤
      acceptG G (e+n) (i+1) u * value P y) :
    IntegrableOn (pay G P T (e+n) i t x (runG G P T e n (i+1))) (Set.Ioi 0) ∧
    runG G P T e (n+1) i t x ≤ acceptG G (e+(n+1)) i t * value P x := by
  let F := pay G P T (e+n) i t x (runG G P T e n (i+1))
  have hv := (G i).pos
  have jump (s : ℝ) (hs : 0 < s) (h : s ≤ T-t) :
      F s ≤ gap (G i).rate s * future G (e+n) i t s *
        (P.A x + P.B x*exp (-3*s)*(1+3/(G i).rate)) := by
    have h' : t+s ≤ T := by linarith
    unfold F
    rw [pay,ite_eq_right (not_lt.mpr h),future,← mul_assoc]
    have bnd := integral_mono_of_nonneg (Eventually.of_forall (D.nnRun G T e n (i+1) (t+s)))
      ((D.int x s hs).const_mul (acceptG G (e+n) (i+1) (t+s)))
      (Eventually.of_forall (ih _ h'))
    rw [integral_const_mul] at bnd
    rw [mul_assoc (gap (G i).rate s * (G i).score (t+s))]
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg (nn hv _) ((G i).law.pos _))
    apply bnd.trans
    apply mul_le_mul_of_nonneg_left _ ((acceptG_law G _ _).pos _)
    apply (D.mean x s hs).trans
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add le_rfl
      (div_le_div_of_nonneg_left (by norm_num) hv (G i).le))
      (mul_nonneg (P.nonneg x) (exp_pos _).le))
  have stop (s : ℝ) (hs : T-t < s) :
      F s ≤ gap (G i).rate s * future G (e+n) i t s *
        (P.A x+P.B x*exp (-3*(T-t))) := by simp [F,pay,hs]
  have int : IntegrableOn F (Set.Ioi 0) := by
    apply ((weighted (integ hv 0) (future_law G (e+n) i t)).mul_const
      (P.A x + P.B x*(1+3/(G i).rate))).mono'
    · exact ((D.payMeas G T (D.runMeas G T e n (i+1)) (e+n) i).comp
        (measurable_prodMk_left (x := (t,x)))).aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have ps : 0 < s := hs
    have hn : 0 ≤ F s := D.nnPay G T (D.nnRun G T e n (i+1)) _ _ _ _ _
    rw [Real.norm_of_nonneg hn]
    have a := mul_nonneg (nn hv s) ((future_law G (e+n) i t).pos s)
    have b : 1 ≤ 1+3/(G i).rate := by have : 0 < 3/(G i).rate := by positivity
                                      linarith
    rcases lt_or_ge (T-t) s with h|h
    · exact (stop s h).trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl
        (mul_le_mul_of_nonneg_left ((exp_le_one_iff.mpr (by linarith : -3*(T-t) ≤ 0)).trans b)
          (P.nonneg x))) a)
    · exact (jump s ps h).trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl
        (mul_le_mul_of_nonneg_right
          (mul_le_of_le_one_right (P.nonneg x) (exp_le_one_iff.mpr (by linarith)))
          (zero_le_one.trans b))) a)
  refine ⟨int,?_⟩
  rw [runG,Nat.add_succ e n,value]
  conv_rhs => lhs; rw [acceptG]
  exact oneStep hv (sub_nonneg.mpr ht) (future_law G (e+n) i t)
    _ _ (P.nonneg x) F int stop jump

theorem regular : Assumptions G P T := by
  have b (e n i : ℕ) (t : ℝ) (ht : t ≤ T) (x : σ) :
      runG G P T e n i t x ≤ acceptG G (e+n) i t * value P x := by
    induction n generalizing i t x with
    | zero => exact le_rfl
    | succ n ih => exact (D.step G T e n i t x ht (ih _)).2
  refine ⟨D.mean,D.int,?_,fun x t e n i ht => (D.step G T e n i t x ht (b e n _)).1⟩
  intro x s t e n i hs ht
  apply ((D.int x s hs).const_mul (acceptG G (e+n) i (t+s))).mono'
  · exact ((D.runMeas G T e n i).comp
      (measurable_prodMk_left (x := t+s))).aestronglyMeasurable
  exact Eventually.of_forall fun y => by
    rw [Real.norm_of_nonneg (D.nnRun G T e n i (t+s) y)]
    exact b e n i _ ht y
end Data
end Draw
#print axioms Draw.Rule.kernelMeas
#print axioms Draw.Data.regular
