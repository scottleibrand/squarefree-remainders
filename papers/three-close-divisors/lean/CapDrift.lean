import CapCell
namespace CapHistory
open Real MeasureTheory Set PowerGate AiryClock PDF
noncomputable section
variable {v b : ℝ} {G : ℕ → Gate b} (P : Plan v G)

/-- Conditional on all the time scores, the next-gap density is at most
one. The statement is unnormalized and works even for zero total mass. -/
theorem conditionalCap (rate : b ≤ 1) (n i : ℕ)
    (last : (G (i+1+n)).rate = v) (t s : ℝ) (hs : 0 ≤ s) :
    P.original i t s * P.norm n (i+1) (t+s) ≤ P.norm (n+1) i t := by
  have law := future_law G n i t
  have h := (G i).pos
  have z := age G n i t s hs
  have a : gap (G i).rate s * future G n i t s ≤ acceptG G (n+1) i t := by
    apply z.trans
    apply le_trans _ (setIntegral_mono_set (weighted (integ h 0) law)
      (Filter.Eventually.of_forall fun r => mul_nonneg (nn h r) (law.pos r))
      (Filter.Eventually.of_forall (fun r (h : r ∈ Ioi s) => Ioi_subset_Ioi hs h)))
    exact mul_le_of_le_one_left (integral_nonneg (fun r => mul_nonneg (nn h r) (law.pos r))) rate
  rw [P.normal _ _ _ last, P.normal (n+1) _ _ (by rw [show i+(n+1)=i+1+n by omega];exact last),
    ← mul_assoc,P.one _ i t s last,mul_assoc,mul_assoc]
  exact mul_le_mul_of_nonneg_left a (P.nnCost ..)

/-- Exponential potential for the radius. Large values contract after
one gap of length at least cutTime. The short gaps have small mass. -/
def cutTime (l : ℝ) := exp (-l)/2
def cutLoad (l : ℝ) := 2+4*exp l
def debit (l : ℝ) := exp (l * (1+cutLoad l))

theorem largeGap (l : ℝ) (hl : 1 ≤ l) (X s : ℝ) (hx : 0 ≤ X)
    (hs : cutTime l ≤ s) :
    exp (l*(1+exp (-s)*X)) ≤ debit l + exp (l*X)/2 := by
  have ll : 0 ≤ l := by linarith
  have h : 0 < cutTime l := by unfold cutTime; positivity
  have le : exp (-s) ≤ 1 := exp_le_one_iff.mpr (by linarith)
  rcases le_total X (cutLoad l) with a|a
  · have z : 1+exp (-s)*X ≤ 1+cutLoad l :=
      add_le_add le_rfl ((mul_le_of_le_one_left hx le).trans a)
    exact le_add_of_le_of_nonneg
      (exp_le_exp.mpr (mul_le_mul_of_nonneg_left z ll)) (by positivity)
  have e : exp (-s)*(1+cutTime l) ≤ 1 := by
    rw [exp_neg,inv_mul_le_iff₀ (exp_pos _),mul_one]
    linarith [add_one_le_exp s]
  have k : exp (-s)*cutLoad l ≤ cutLoad l-2 := by
    have r : (1+cutTime l) * (4*exp l) = cutLoad l := by
      unfold cutLoad cutTime
      have eq : exp (-l)*exp l = 1 := by rw [←exp_add,neg_add_cancel,exp_zero]
      linarith
    rw [←r,←mul_assoc]
    linarith only [mul_le_mul_of_nonneg_right e (by positivity : 0 ≤ 4*exp l),r,
      show cutLoad l = 2+4*exp l from rfl]
  have d : 1+exp (-s)*X ≤ X-1 := by
    linarith [mul_le_of_le_one_left (sub_nonneg.mpr a) le]
  have g : l*(1+exp (-s)*X) ≤ l*X-1 := by linarith [mul_le_mul_of_nonneg_left d ll]
  apply le_add_of_nonneg_of_le (exp_pos _).le
  apply (exp_le_exp.mpr g).trans
  rw [exp_sub]
  exact div_le_div_of_nonneg_left (exp_pos _).le (by norm_num) (by linarith [add_one_le_exp 1])

lemma nextIntegral (n i : ℕ) (t : ℝ) :
    IntegrableOn (fun s => P.original i t s * P.norm n (i+1) (t+s)) (Ioi 0) := by
  apply (integ P.pos 0).mono'
  · have m : Measurable (P.original i t) := (Model.originalM P i).comp measurable_prodMk_left
    exact (m.mul ((Model.normM P n (i+1)).comp
      (measurable_const.add measurable_id))).aestronglyMeasurable
  filter_upwards with s
  have z := Model.rawBounds P i t s
  have a := Model.normBounds P n (i+1) (t+s)
  rw [Real.norm_of_nonneg (mul_nonneg z.1 a.1)]
  exact (mul_le_of_le_one_right z.1 a.2).trans z.2

theorem amortize (rate : b ≤ 1) (n i : ℕ) (last : (G (i+1+n)).rate = v)
    (t l X C : ℝ) (hl : 1 ≤ l) (hx : 0 ≤ X)
    {f : ℝ → ℝ} (hf : ∀ s, 0 < s → 0 ≤ f s ∧
      f s ≤ P.norm n (i+1) (t+s) * (exp (l*(1+exp (-s)*X)) + C)) :
    (∫ s in Ioi 0, P.original i t s * f s) ≤
      P.norm (n+1) i t * (exp (l*X) + debit l + C) := by
  let Z := P.norm (n+1) i t
  let d := fun s => P.original i t s * P.norm n (i+1) (t+s)
  have z : 0 ≤ Z := (Model.normBounds ..).1
  have hi : IntegrableOn d (Ioi 0) := nextIntegral P n i t
  have mass : (∫ s in Ioi 0, d s) = Z := by unfold Z;rw [Plan.norm]
  let K := Z*exp (l*X)*exp l
  let F := (Ioc 0 (cutTime l)).indicator (fun _ : ℝ => K)
  have nn : 0 ≤ K := by unfold K; positivity
  have hF : Integrable F := (integrable_indicator_iff measurableSet_Ioc).mpr
    (integrableOn_const (by rw [Real.volume_Ioc];exact ENNReal.ofReal_ne_top))
  have full : (∫ s in Ioi 0, F s) = Z*exp (l*X)/2 := by
    unfold F
    rw [setIntegral_indicator measurableSet_Ioc,inter_eq_self_of_subset_right
      (show Ioc 0 (cutTime l) ⊆ Ioi 0 from fun _ h => h.1),
      setIntegral_const,volume_real_Ioc,sub_zero,max_eq_left (by unfold cutTime;positivity),
      smul_eq_mul]
    unfold K cutTime
    have a : exp (-l)*exp l = 1 := by rw [←exp_add,neg_add_cancel,exp_zero]
    linear_combination Z*exp (l*X)/2*a
  let A := debit l + exp (l*X)/2 + C
  have one (s : ℝ) (hs : 0 < s) :
      P.original i t s * f s ≤ d s*A + F s := by
    apply (mul_le_mul_of_nonneg_left (hf s hs).2 (Model.rawBounds P i t s).1).trans
    rw [← mul_assoc]
    have y : 0 ≤ d s := mul_nonneg (Model.rawBounds ..).1 (Model.normBounds ..).1
    change d s * _ ≤ d s*A + F s
    rcases le_total s (cutTime l) with small|large
    · have q : l*(1+exp (-s)*X) ≤ l*X+l := by
        have p := mul_le_of_le_one_left hx (exp_le_one_iff.mpr (neg_nonpos.mpr hs.le))
        linarith only [mul_le_mul_of_nonneg_left p (by linarith : 0 ≤ l)]
      have j : d s * exp (l*(1+exp (-s)*X)) ≤ K := by
        rw [show K = Z * exp (l*X+l) by unfold K;rw [exp_add,mul_assoc]]
        exact mul_le_mul (conditionalCap P rate n i last t s hs.le)
          (exp_le_exp.mpr q) (exp_pos _).le z
      rw [show F s = K from indicator_of_mem (show s ∈ Ioc 0 (cutTime l) from ⟨hs,small⟩) _,
        mul_add,add_comm]
      exact add_le_add (mul_le_mul_of_nonneg_left
        (show C ≤ A by unfold A debit;exact le_add_of_nonneg_left (by positivity)) y) j
    · have zz : 0 ≤ F s := indicator_nonneg (fun _ _ => nn) _
      exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left
        (add_le_add (largeGap l hl X s hx large) le_rfl) y) zz
  have major : IntegrableOn (fun s => d s*A + F s) (Ioi 0) :=
    (hi.mul_const A).add hF.integrableOn
  apply (integral_mono_of_nonneg (f:=fun s => P.original i t s * f s)
    _ major _).trans
  · rw [integral_add (hi.mul_const A) hF.integrableOn,integral_mul_const,mass,full]
    change Z*A+_ ≤ Z*_
    unfold A
    exact le_of_eq (by ring)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s h
    exact mul_nonneg (Model.rawBounds P i t s).1 (hf s h).1
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s h
    exact one s h
end
end CapHistory
#print axioms CapHistory.conditionalCap
#print axioms CapHistory.largeGap
#print axioms CapHistory.amortize
