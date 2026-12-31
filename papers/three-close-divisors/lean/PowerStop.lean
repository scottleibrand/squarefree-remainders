import PowerGate
import AirySelect
namespace PowerGate
open AiryClock MeasureTheory Real
noncomputable section
variable {w : ℝ} (G : ℕ → Gate w) {σ : Type*} [MeasurableSpace σ] (P : Search σ) (T : ℝ)

def future (m i : ℕ) (t s : ℝ) :=
  (G i).score (t+s) * acceptG G m (i+1) (t+s)
theorem future_law (m i : ℕ) (t : ℝ) : Likelihood (future G m i t) := by
  have h := both (G i).law (acceptG_law G m (i+1))
  exact ⟨fun _ _ z => h.mono (add_le_add_right z _),fun _ => h.pos _,fun _ => h.bound _⟩

theorem age (m i : ℕ) (t s : ℝ) (hs : 0 ≤ s) :
    gap (G i).rate s * future G m i t s ≤
    w * ∫ r in Set.Ioi s, gap (G i).rate r * future G m i t r := by
  have hv := (G i).pos
  have h := future_law G m i t
  have z (r : ℝ) := mul_nonneg (nn hv r) (h.pos r)
  apply le_trans _ (mul_le_mul_of_nonneg_right (G i).le
    (setIntegral_nonneg measurableSet_Ioi (fun r _ => z r)))
  apply AiryHazard.hazard hv _ ((weighted (integ hv 0) h).mono_set (Set.Ioi_subset_Ioi hs))
  intro r hr
  rw [mul_right_comm]
  have e : gap (G i).rate s * exp (-(G i).rate*(r-s)) = gap (G i).rate r := by
    unfold gap
    rw [mul_assoc,← exp_add]; ring_nf
  rw [e]
  exact mul_le_mul_of_nonneg_left (h.mono hr.le) (nn hv _)

/-- m is the number of subsequent scored gaps. Terminal stopping before
their arrival retains their conditional weight. -/
def pay (m i : ℕ) (t : ℝ) (x : σ) (f : ℝ → σ → ℝ) (s : ℝ) :=
  if T-t < s then gap (G i).rate s * future G m i t s * (P.A x+P.B x*exp (-3*(T-t)))
  else gap (G i).rate s * (G i).score (t+s) * ∫ y, f (t+s) y ∂P.mark x s

def runG (extra : ℕ) : ℕ → ℕ → ℝ → σ → ℝ
  | 0,i,t,x => acceptG G extra i t * value P x
  | n+1,i,t,x => ∫ s in Set.Ioi 0, pay G P T (extra+n) i t x
      (fun u => runG extra n (i+1) u) s

structure Assumptions : Prop where
  localMean : ∀ x s, 0 < s →
    (∫ y, value P y ∂P.mark x s) ≤ P.A x + P.B x * exp (-3*s) * (1+3/w)
  markInt : ∀ x s, 0 < s → Integrable (value P) (P.mark x s)
  futureInt : ∀ x s t e n i, 0 < s → t+s ≤ T →
    Integrable (runG G P T e n i (t+s)) (P.mark x s)
  gapInt : ∀ x t e n i, t ≤ T →
    IntegrableOn (pay G P T (e+n) i t x (fun u => runG G P T e n (i+1) u)) (Set.Ioi 0)

theorem stoppedG (reg : Assumptions G P T) (extra n i : ℕ)
    (t : ℝ) (ht : t ≤ T) (x : σ) :
    runG G P T extra n i t x ≤ acceptG G (extra+n) i t * value P x := by
  induction n generalizing x i t with
  | zero => exact le_rfl
  | succ n ih =>
    rw [runG,Nat.add_succ extra n,value]
    conv_rhs => lhs; rw [acceptG]
    have hv := (G i).pos
    refine oneStep hv (sub_nonneg.mpr ht) (future_law G (extra+n) i t)
      _ _ (P.nonneg x) _ (reg.gapInt x t extra n i ht) ?_ ?_
    · intro s hs
      simp only [pay,ite_eq_left hs,le_refl]
    · intro s hs h
      have ht' : t+s ≤ T := by linarith
      rw [pay,ite_eq_right (not_lt.mpr h),future,← mul_assoc]
      have bnd := integral_mono (reg.futureInt x s t extra n (i+1) hs ht')
        ((reg.markInt x s hs).const_mul (acceptG G (extra+n) (i+1) (t+s)))
        (fun y => ih _ _ ht' y)
      rw [integral_const_mul] at bnd
      rw [mul_assoc (gap (G i).rate s * (G i).score (t+s))]
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg (nn hv _) ((G i).law.pos _))
      apply bnd.trans
      apply mul_le_mul_of_nonneg_left _ ((acceptG_law G _ _).pos _)
      apply (reg.localMean x s hs).trans
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add le_rfl
        (div_le_div_of_nonneg_left (by norm_num) hv (G i).le))
        (mul_nonneg (P.nonneg x) (exp_pos _).le))
end
end PowerGate
#print axioms PowerGate.age
#print axioms PowerGate.stoppedG

namespace PowerGate
open MeasureTheory Real AiryClock
/-- Integrate the restart over a finite, possibly unnormalized clock-and-mark law.
This version loses the full exp(2δD), harmless for the polynomial exponent. -/
theorem selected {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (Y f : Ω → ℝ) (K M mass moment : ℝ) (hk : 0 ≤ K) (hy : ∀ x, 0 ≤ Y x)
    (hf : Integrable f μ) (hi : Integrable Y μ)
    (h : ∀ x, f x ≤ K*(exp (-3*M/8)*Y x ^ (1/8:ℝ)))
    (hμ : μ.real Set.univ ≤ mass)
    (hm : (∫ x, Y x ∂μ) ≤ exp (2*M)*moment) :
    (∫ x, f x ∂μ) ≤ K*exp (-M/8)*(mass+moment) := by
  have b : ∀ x, f x ≤ K*exp (-M/8)*(1+exp (-2*M)*Y x) := by
    intro x
    rw [mul_assoc]
    exact (h x).trans (mul_le_mul_of_nonneg_left (affine M _ (hy x)) hk)
  have z := integral_mono hf (((integrable_const (1:ℝ)).add
    (hi.const_mul (exp (-2*M)))).const_mul (K*exp (-M/8))) b
  simp only [Pi.add_apply] at z
  rw [integral_const_mul,integral_add (integrable_const _) (hi.const_mul _),
    integral_const_mul,integral_const,smul_eq_mul,mul_one] at z
  have m := mul_le_mul_of_nonneg_left hm (exp_pos (-2*M)).le
  rw [← mul_assoc,← exp_add,show -2*M+2*M=0 by ring,exp_zero,one_mul] at m
  exact z.trans (mul_le_mul_of_nonneg_left (add_le_add hμ m) (mul_nonneg hk (exp_pos _).le))
end PowerGate
#print axioms PowerGate.selected
