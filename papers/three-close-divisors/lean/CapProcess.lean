import CapAllHits

/-! A finite exponential gap clock. The mark at an arrival has its actual
conditional density. No future count is built into either transition. -/
namespace CapHistory
open MeasureTheory Set Real PowerGate AiryClock PDF
noncomputable section
abbrev Trace := Hist × Hist

def nextTime (u : Hist) (s : ℝ) := push (u 0+s) u
def advanceBy (p : Trace) (s y : ℝ) : Trace := (nextTime p.1 s,push y p.2)

lemma nextTimeM : Measurable (fun p : Hist × ℝ => nextTime p.1 p.2) :=
  pushMeas.comp (show Measurable (fun p : Hist × ℝ => (p.1 0+p.2,p.1)) by fun_prop)

lemma advanceByM : Measurable (fun a : (Trace × ℝ) × ℝ => advanceBy a.1.1 a.1.2 a.2) :=
  (nextTimeM.comp (measurable_fst.fst.fst.prodMk measurable_fst.snd)).prodMk
    (pushMeas.comp (measurable_snd.prodMk measurable_fst.fst.snd))

lemma nextOld (u : Hist) (s : ℝ) : dropH 1 (nextTime u s) = u := by
  unfold nextTime; rw [dropPush 0,dropZero]

variable {v b : ℝ} {G : ℕ → Gate b} (P : Plan v G)

def scoreAt (i : ℕ) (t : ℝ) :=
  P.hard i t * exp (-((G i).rate-(G (i+1)).rate)*|t-P.center i|)

theorem scorePay (i : ℕ) : Pay (scoreAt P i) := by
  have m := (P.hardLaw i).mono.measurable
  apply Pay.unit
  · unfold scoreAt
    exact m.mul (by fun_prop)
  intro t
  have z := exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (sub_nonneg.mpr (P.falling i))) (abs_nonneg (t-P.center i)))
  exact ⟨mul_nonneg ((P.hardLaw i).pos t) (exp_pos _).le,
    (mul_le_of_le_one_right ((P.hardLaw i).pos t) z).trans ((P.hardLaw i).bound t)⟩

theorem scoreEval (i : ℕ) (t : ℝ) (f : ℝ → ℝ) :
    (∫ s, scoreAt P i (t+s) * f s ∂(delay P.pos).law) =
      ∫ s in Ioi 0, P.original i t s * f s := by
  rw [delayEval]
  simp only [scoreAt,Plan.original,mul_assoc]

def times : ℕ → ℕ → Hist → (Hist → ℝ) → ℝ
  | 0,_,u,f => f u
  | n+1,i,u,f => ∫ s, scoreAt P i (u 0+s) * times n (i+1) (nextTime u s) f ∂(delay P.pos).law

def paths : ℕ → ℕ → Trace → (Trace → ℝ) → ℝ
  | 0,_,p,f => f p
  | n+1,i,p,f => ∫ s, scoreAt P i (p.1 0+s) *
      (∫ y, paths n (i+1) (advanceBy p s y) f ∂(marks (p.1 0+s)).law) ∂(delay P.pos).law

variable {A : Type*} [MeasurableSpace A]

theorem timesPay (n i : ℕ) {u : A → Hist} (mu : Measurable u)
    {f : A → Hist → ℝ} (hf : Pay (Function.uncurry f)) :
    Pay (fun a => times P n i (u a) (f a)) := by
  induction n generalizing i A with
  | zero => exact hf.comp (measurable_id.prodMk mu)
  | succ n ih =>
    -- Generalize the prefix parameter along with the clock.
    exact Pay.mean (u:=fun a s => scoreAt P i (u a 0+s) *
      times P n (i+1) (nextTime (u a) s) (f a))
      (((scorePay P i).comp ((((measurable_pi_apply 0).comp mu).comp
        measurable_fst).add measurable_snd)).mul
        (ih (i+1) (nextTimeM.comp ((mu.comp measurable_fst).prodMk measurable_snd))
          (f:=fun a => f a.1) (hf.comp (measurable_fst.fst.prodMk measurable_snd)))) _

theorem pathsPay (n i : ℕ) {p : A → Trace} (mp : Measurable p)
    {f : A → Trace → ℝ} (hf : Pay (Function.uncurry f)) :
    Pay (fun a => paths P n i (p a) (f a)) := by
  induction n generalizing i A with
  | zero => exact hf.comp (measurable_id.prodMk mp)
  | succ n ih =>
    have mt : Measurable (fun a : A × ℝ => (p a.1).1 0 + a.2) :=
      (((measurable_pi_apply 0).comp mp.fst).comp measurable_fst).add measurable_snd
    have ma : Measurable (fun a : (A × ℝ) × ℝ => advanceBy (p a.1.1) a.1.2 a.2) :=
      advanceByM.comp (((mp.comp measurable_fst.fst).prodMk measurable_fst.snd).prodMk measurable_snd)
    have g := ih (i+1) ma (f:=fun a => f a.1.1) (hf.comp (measurable_fst.fst.fst.prodMk measurable_snd))
    have r := markedPay mt (g:=fun a y => paths P n (i+1) (advanceBy (p a.1) a.2 y) (f a.1)) g
    exact Pay.mean (u:=fun a s => scoreAt P i ((p a).1 0+s) *
        ∫ y, paths P n (i+1) (advanceBy (p a) s y) (f a) ∂(marks ((p a).1 0+s)).law)
      (((scorePay P i).comp mt).mul r) _

lemma timeFn (n i : ℕ) {f : Hist → ℝ} (h : Pay f) : Pay (fun u => times P n i u f) :=
  timesPay P n i measurable_id (f:=fun _ => f) (h.comp measurable_snd)

lemma pathFn (n i : ℕ) {f : Trace → ℝ} (h : Pay f) : Pay (fun p => paths P n i p f) :=
  pathsPay P n i measurable_id (f:=fun _ => f) (h.comp measurable_snd)

lemma timesConst (n i : ℕ) (u : Hist) (r : ℝ) :
    times P n i u (fun _ => r) = P.norm n i (u 0)*r := by
  induction n generalizing i u with
  | zero => simp [times,Plan.norm]
  | succ n ih =>
    rw [times,scoreEval,Plan.norm,← integral_mul_const]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro s _
    dsimp only
    rw [ih,mul_assoc]
    rfl

lemma pathsConst (n i : ℕ) (p : Trace) (r : ℝ) :
    paths P n i p (fun _ => r) = P.norm n i (p.1 0)*r := by
  induction n generalizing i p with
  | zero => simp [paths,Plan.norm]
  | succ n ih =>
    rw [paths,scoreEval,Plan.norm,← integral_mul_const]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro s _
    dsimp only
    simp_rw [ih]
    simp [advanceBy,nextTime,push,mul_assoc]

lemma tower (a n i : ℕ) (p : Trace) (f : Trace → ℝ) :
    paths P (a+n) i p f = paths P a i p (fun z => paths P n (i+a) z f) := by
  induction a generalizing i p with
  | zero => simp [paths]
  | succ a ih =>
    rw [Nat.succ_add,paths,paths]
    simp_rw [ih,show i+1+a=i+(a+1) by omega]
end
end CapHistory
#print axioms CapHistory.pathsPay
#print axioms CapHistory.tower
