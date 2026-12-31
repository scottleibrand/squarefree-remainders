import TripleGaps

namespace TripleCount
open Finset Real MeasureTheory Filter
open scoped Classical ENNReal
noncomputable section

variable {n N : ℕ} {w v : ℝ}

def charged (d : ℕ → ℝ) (x : Times n) :=
  proposal d (gaps x) n * exp (charge d (walk d x) n)

def weightIntegral (d : ℕ → ℝ) (E : Set (Times n)) :=
  ∫ x in E, charged d x

theorem integralTransfer (hv : 0 < v) (d : ℕ → ℝ)
    (hd : ∀ i < n, 0 < d i) (last : (d n)⁻¹ = v)
    {E : Set (Times n)} (me : MeasurableSet E)
    (track : ∀ x ∈ E, Track N w (arrivals (start N) x))
    (finish : ∀ x ∈ E, partialTime x n ∈ Set.Icc (duration N-1) (duration N)) :
    exp (tiltCost v (duration N) d n-v) * weightIntegral d E ≤
      exp (-duration N) * pathVolume N w n := by
  obtain ⟨fin,b⟩ := transferGaps track
  have : IsFiniteMeasure (MeasureTheory.volume.restrict E) :=
    ⟨by rw [Measure.restrict_apply_univ];exact fin⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_left b (exp_pos _).le)
  rw [mul_comm (exp (-duration N)),←smul_eq_mul (MeasureTheory.volume.real E),←setIntegral_const,weightIntegral,←integral_const_mul]
  refine integral_mono_of_nonneg ?_ (integrable_const _) ?_
  · exact ae_of_all _ fun x => mul_nonneg (exp_pos _).le (mul_nonneg
      (prod_nonneg fun i hi => mul_nonneg
        (inv_nonneg.mpr (hd i (mem_range.mp hi)).le) (exp_pos _).le) (exp_pos _).le)
  filter_upwards [ae_restrict_mem me] with x hx
  have g := terminalCost hv (duration N) n d (gaps x) (walk d x) hd last
    (by simp [walk]) (fun i _ => by rw [walk,walk,sum_range_succ];ring) (finish x hx)
  refine le_trans (le_of_eq ?_) g.1
  dsimp only [charged]
  rw [sub_eq_add_neg,exp_add,exp_add]
  ring

/-- Independent gap-density input, including cost of the final unit interval.
The event may be chosen separately for each count. -/
def WalkLower (cost s : ℕ → ℝ) :=
  ∀ w : ℝ, 0 < w → ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
    ∃ (U : Tiles) (v : ℝ) (d : ℕ → ℕ → ℝ) (E : ∀ n, Set (Times n)),
    0 < v ∧ (∀ n ∈ U, (∀ i < n, 0 < d n i) ∧ (d n n)⁻¹ = v ∧ MeasurableSet (E n) ∧
      ∀ x ∈ E n, Track N w (arrivals (start N) x) ∧
        partialTime x n ∈ Set.Icc (duration N-1) (duration N)) ∧
    exp (-cost N - ε*s N) ≤
      ∑ n ∈ U, exp (tiltCost v (duration N) (d n) n-v) * weightIntegral (d n) (E n)

theorem walkArrival {cost s : ℕ → ℝ} (h : WalkLower cost s)
    (scale : ∀ᶠ N in atTop, L N ≤ s N) : Arrival cost s := by
  intro w hw ε he
  filter_upwards [h w hw _ (half_pos he),scale,startCost (half_pos he),
    logLimit.eventually (eventually_gt_atTop 0)] with N hu ho hs hn
  obtain ⟨U,v,d,E,hv,ok,low⟩ := hu
  refine ⟨U,?_⟩
  have z := low.trans (sum_le_sum (fun n h' =>
    integralTransfer hv (d n) (ok n h').1 (ok n h').2.1 (ok n h').2.2.1
      (fun x hx => ((ok n h').2.2.2 x hx).1) (fun x hx => ((ok n h').2.2.2 x hx).2)))
  rw [←mul_sum] at z
  apply le_of_mul_le_mul_left _ (exp_pos (-duration N))
  refine le_trans ?_ z
  rw [←exp_log hn,←exp_add,←exp_add,exp_le_exp]
  unfold duration T
  linarith [mul_le_mul_of_nonneg_left ho (half_pos he).le]

theorem walkPower {β C p : ℝ} (h : WalkLower (price β C p) L)
    (u : Upper (price β C p) L) : Band exceptions (fun N => log N - price β C p N) L :=
  arrivalPower (walkArrival h (Eventually.of_forall fun _ => le_rfl)) u

end
end TripleCount
#print axioms TripleCount.integralTransfer
#print axioms TripleCount.walkArrival
#print axioms TripleCount.walkPower
