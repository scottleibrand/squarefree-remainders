import CapProcess
namespace CapHistory
open MeasureTheory Real PowerGate AiryClock PDF
noncomputable section
variable {v b : ℝ} {G : ℕ → Gate b} (P : Plan v G)

/-- A time integral only evaluates a function on continuations of the
given history, even if the integrand carries an arbitrary extra score. -/
lemma timesCongr (n i : ℕ) (u : Hist) {f g : Hist → ℝ}
    (eq : ∀ z, dropH n z = u → f z = g z) :
    times P n i u f = times P n i u g := by
  induction n generalizing i u with
  | zero => exact eq u (dropZero _)
  | succ n ih =>
    rw [times,times]
    apply integral_congr_ae
    filter_upwards with s
    refine congrArg (_ * ·) (ih _ _ (fun z h => eq z ?_))
    rw [Nat.add_comm n 1,← dropDrop,h,nextOld]

/-- Pull a frozen independent mark through all later time scores.
The waiting rate may enter the score, but never depends on the mark. -/
lemma timeSwap {A : Type*} [MeasurableSpace A] (μ : Measure A) [IsProbabilityMeasure μ]
    (n i : ℕ) (u : Hist) {f : A → Hist → ℝ} (hf : Pay (Function.uncurry f)) :
    (∫ y, times P n i u (f y) ∂μ) = times P n i u (fun z => ∫ y, f y z ∂μ) := by
  induction n generalizing i u with
  | zero => rfl
  | succ n ih =>
    simp_rw [times]
    have step : Pay (Function.uncurry (fun y s => scoreAt P i (u 0+s) *
        times P n (i+1) (nextTime u s) (f y))) :=
      ((scorePay P i).comp (measurable_const.add measurable_snd)).mul
        (timesPay P n (i+1) (nextTimeM.comp (measurable_const.prodMk measurable_snd))
          (f:=fun p => f p.1) (hf.comp (measurable_fst.fst.prodMk measurable_snd)))
    rw [integral_integral_swap (step.int (μ.prod (delay P.pos).law))]
    simp_rw [integral_const_mul,ih]

lemma avgOldest (n : ℕ) (u h : Hist) (f : Hist → ℝ) :
    avg (n+1) u h f =
      ∫ y, avg n u (push y h) f ∂(marks (u n)).law := by
  induction n generalizing u f with
  | zero => rfl
  | succ n ih =>
    rw [avg,ih]
    rfl

theorem timesThenMarks (n i : ℕ) (p : Trace) {f : Trace → ℝ} (hf : Pay f) :
    paths P n i p f =
      times P n i p.1 (fun u => avg n u p.2 (fun h => f (u,h))) := by
  induction n generalizing i p with
  | zero => rfl
  | succ n ih =>
    rw [paths,times]
    apply integral_congr_ae
    filter_upwards with s
    congr 1
    simp_rw [ih]
    let g := fun y u => avg n u (push y p.2) (fun h => f (u,h))
    have mg : Pay (Function.uncurry g) :=
      avgPay n measurable_snd (pushMeas.comp (measurable_fst.prodMk measurable_const))
        (f:=fun a h => f (a.2,h)) (hf.comp (measurable_fst.snd.prodMk measurable_snd))
    change (∫ y, times P n (i+1) (nextTime p.1 s) (g y) ∂(marks (p.1 0+s)).law) = _
    rw [timeSwap P _ _ _ _ mg]
    apply timesCongr
    intro z hz
    have e : z n = p.1 0+s := by
      simpa [dropH,nextTime,push] using congrFun hz 0
    rw [avgOldest,e]
end
end CapHistory
#print axioms CapHistory.timeSwap
#print axioms CapHistory.timesThenMarks
