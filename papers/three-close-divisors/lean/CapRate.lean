import CapUnbounded
namespace CapHistory
open MeasureTheory Real Set PowerGate AiryClock PDF
noncomputable section

/-- Trivial scores at rate one. Its declared gate endpoint is irrelevant. -/
def unscored : Two 1 0 where
  hv := zero_lt_one
  hd := le_rfl
  N := 1
  J := 0
  j := 0
  early := by decide
  mark := le_rfl
  wall := fun _ => 0
  endpoint := 0

lemma unscoredRaw (i : ℕ) (t s : ℝ) :
    unscored.plan.original i t s = gap 1 s := by
  rw [Two.raw]
  simp [unscored,Two.hard]

def plain (n : ℕ) (p : Trace) (f : Trace → ℝ) := paths unscored.plan n 0 p f

variable {v b : ℝ} {G : ℕ → Gate b} (P : Plan v G)

def scores : ℕ → ℕ → Hist → ℝ
  | 0,_,_ => 1
  | n+1,i,u => scoreAt P i (u n) * scores n (i+1) u

def likelihood (v : ℝ) (n : ℕ) (t u : ℝ) := v^n * exp ((1-v)*(u-t))

theorem densityStep (n i : ℕ) (t s : ℝ) (u : Hist) (e : u n = t+s) :
    gap 1 s * (likelihood v (n+1) t (u 0) * scores P (n+1) i u) =
    P.original i t s * (likelihood v n (t+s) (u 0) * scores P n (i+1) u) := by
  rw [scores,e]
  have a : P.original i t s = gap v s * scoreAt P i (t+s) := mul_assoc .. 
  have q : gap 1 s * likelihood v (n+1) t (u 0) =
      gap v s * likelihood v n (t+s) (u 0) := by
    unfold gap likelihood
    rw [pow_succ,show (1-v)*(u 0-t)=(1-v)*s+(1-v)*(u 0-(t+s)) by ring,
      exp_add]
    have r : exp (-(1:ℝ)*s)*exp ((1-v)*s) = exp (-v*s) := by
      rw [←exp_add];congr 1;ring
    rw [←r];ring
  rw [a,←mul_assoc,q];ring

def afterMark (p : Trace) (f : Trace → ℝ) (s : ℝ) :=
  ∫ y, f (advanceBy p s y) ∂(marks (p.1 0+s)).law

theorem markPay (p : Trace) {f : Trace → ℝ} (hf : Pay f) :
    Pay (afterMark p f) := by
  have m : Measurable (fun s : ℝ => p.1 0+s) := measurable_const.add measurable_id
  exact markedPay m (g:=fun s y => f (advanceBy p s y))
    (hf.comp (advanceByM.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)))

lemma rawInt (i : ℕ) (p : Trace) {f : Trace → ℝ} (hf : Pay f) :
    IntegrableOn (fun s => P.original i (p.1 0) s * afterMark p f s) (Ioi 0) := by
  have m : Measurable (P.original i (p.1 0)) := (Model.originalM P i).comp measurable_prodMk_left
  obtain ⟨B,hb,h⟩ := (markPay p hf).sup
  apply ((integ P.pos 0).mul_const B).mono' (m.mul (markPay p hf).meas).aestronglyMeasurable
  filter_upwards with s
  have a := Model.rawBounds P i (p.1 0) s
  have z := (markPay p hf).nn s
  rw [Pi.mul_apply,Real.norm_of_nonneg (mul_nonneg a.1 z)]
  exact mul_le_mul a.2 (h s) z (nn P.pos _)

/-- Apply a likelihood comparison on terminal paths, keeping all labels
and gaps. The coefficient for the next step may depend on the observed
gap, but the law of its mark is unchanged. -/
theorem compareRate (n i : ℕ) (p : Trace) (C : ℝ) (hc : 0 ≤ C)
    {f g : Trace → ℝ} (hf : Pay f) (hg : Pay g)
    (h : ∀ q, back n q=p → p.1 0 ≤ q.1 0 → (Legal p → Legal q) →
      f q ≤ C * (likelihood v n (p.1 0) (q.1 0) * scores P n i q.1) * g q) :
    paths unscored.plan n i p f ≤ C * paths P n i p g := by
  induction n generalizing i p C with
  | zero =>
    simpa [paths,scores,likelihood] using h p (backZero _) le_rfl id
  | succ n ih =>
    rw [paths,paths,scoreEval,scoreEval,← integral_const_mul]
    apply setIntegral_mono_on (rawInt unscored.plan i p (pathFn _ n (i+1) hf))
      ((rawInt P i p (pathFn _ n (i+1) hg)).const_mul _) measurableSet_Ioi
    intro s hs
    rw [unscoredRaw]
    let C' := C * P.original i (p.1 0) s / gap 1 s
    have pos : 0 < gap 1 s := by unfold gap; positivity
    have r : 0 ≤ C' := div_nonneg (mul_nonneg hc (Model.rawBounds ..).1) pos.le
    rw [←mul_assoc,mul_comm (gap 1 s),← le_div_iff₀ pos,mul_div_right_comm]
    change afterMark p _ s ≤ C' * afterMark p _ s
    unfold afterMark
    rw [← integral_const_mul]
    have m : Measurable (advanceBy p s) := advanceByM.comp (measurable_prodMk_left (x:=(p,s)))
    apply integral_mono_ae (((pathFn unscored.plan n (i+1) hf).comp m).int _)
      ((((pathFn P n (i+1) hg).comp m).int _).const_mul _)
    filter_upwards [markSupport (p.1 0+s)] with y hy
    apply ih _ _ _ r
    intro q b t l
    have old : back (n+1) q=p := by rw [Nat.add_comm n 1,←backBack,b,backAdvance]
    have eq : q.1 n = p.1 0+s := by
      simpa [back,dropH,advanceBy,nextTime,push] using congrFun (congrArg Prod.fst b) 0
    apply (h q old ((le_add_of_nonneg_right (le_of_lt hs)).trans t)
      (fun h => l (legalStep h hs hy))).trans
    apply le_of_eq
    have step := densityStep P n i (p.1 0) s q.1 eq
    change _ = C' * (likelihood v n (p.1 0+s) _ * _) * _
    unfold C'
    field_simp
    linear_combination C * g q * step
end
end CapHistory
#print axioms CapHistory.compareRate
