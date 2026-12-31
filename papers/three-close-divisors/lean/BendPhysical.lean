import BendVolume

/-! The unmarked lower estimate with a straight entrance, a charged bend
and the T^(-5/6) correction, where T = H^3. -/
noncomputable section
open Real Set MeasureTheory
namespace AiryODE.Bend

variable {H τ T V c σ : ℝ} {m n : ℕ} {s q d : ℕ → ℝ} {B : Box}

/-- The comparison charges may exceed the actual charges on the curved
part. In particular the few crossing steps need no positive lower bound. -/
structure Schedule (B : Box) (τ T V H σ : ℝ) (s q d : ℕ → ℝ) (m n : ℕ) : Prop where
  mean : σ ∈ Icc B.a B.b
  first : 0 < m
  wide : (2*H)^2 ≤ (m:ℝ)*σ^2
  short : (m:ℝ) ≤ T*H^3
  flat : ∀ k < m, s k = σ ∧ q k = 0
  fit : B.fits s d m n
  time : τ*H^2 ≤ n
  last : (n:ℝ) ≤ T*H^3
  variation : turn s d m n ≤ V
  compare : ∀ k, m ≤ k → k < m+n → 0 ≤ q k ∧ q k ≤ scaled d H k

theorem Schedule.pos (p : Schedule B τ T V H σ s q d m n) (k : ℕ) (h : k < m+n) :
    0 < s k := by
  rcases lt_or_ge k m with e|e
  · rw [(p.flat k e).1]
    exact B.ha.trans_le p.mean.1
  · exact B.ha.trans_le (p.fit k e h).1.1

theorem Schedule.weaken (p : Schedule B τ T V H σ s q d m n)
    {E : Set ℝ} (me : MeasurableSet E) :
    straight σ m (run s (scaled d H) (E.indicator (fun _ => 1)) m n) ≤
      ∫ x in paths s 0 (m+n) E, density s q 0 x := by
  let r := fun i => if i < m then (0:ℝ) else scaled d H i
  have b (i : ℕ) (hi : i < m+n) : 0 ≤ q i ∧ q i ≤ r i := by
    unfold r
    by_cases h : i < m
    · simp [h,(p.flat i h).2]
    · simpa only [ite_eq_right h] using p.compare i (by omega) hi
  have c := charge_mono (r := r) le_rfl p.pos (fun i h => (b i h).1)
    (fun i h => (b i h).2) me
  have g (i : ℕ) (a : m ≤ i) (l : ℕ) (f : ℝ → ℝ) :
      run s r f i l = run s (scaled d H) f i l := by
    induction l generalizing i with
    | zero => rfl
    | succ l ih =>
      rw [run,run,ih (i+1) (by omega)]
      simp [r,not_lt.mpr a]
  have f (i : ℕ) (_ : 0 ≤ i) (h : i < 0+m) : s i = σ ∧ r i = 0 := by
    rw [zero_add] at h
    exact ⟨(p.flat _ h).1,by simp [r,h]⟩
  rw [run_add,zero_add,g m le_rfl,run_const f] at c
  exact c

def loss (c T : ℝ) := |log c| + 2*|log T| + 1

theorem loss_pos (c T : ℝ) : 0 < loss c T := by
  unfold loss
  positivity

theorem price (hc : 0 < c) (hT : 0 < T) (hH : 0 < H) (hm : 0 < m)
    (h : (m:ℝ) ≤ T*H^3) (e : ℝ) :
    exp (-e - 5/6 * log (H^3) - loss c T) ≤ c * H^2 / scale m * exp (-e) := by
  have mp : (0:ℝ) < m := by exact_mod_cast hm
  have p := scale_pos hm
  have a := log_le_log mp h
  rw [log_mul hT.ne' (by positivity),log_pow] at a
  have v : log (scale m) = 3/2*log m := by
    rw [scale,log_mul mp.ne' (by positivity),log_sqrt mp.le]
    ring
  rw [← log_le_log_iff (exp_pos _) (by positivity),log_exp,
    log_mul (by positivity) (exp_pos _).ne',log_exp,log_div (by positivity) p.ne',
    log_mul hc.ne' (by positivity),log_pow,log_pow,v,loss]
  push_cast at *
  linarith only [a,neg_le_abs (log c),le_abs_self (log T),abs_nonneg (log T)]

/-- The normalizing constants are uniform in all finite schedules.
Only the deterministic cost and variation concern the comparison array d. -/
theorem physical_lower (B : Box) (ht : 0 < τ) (hT : 0 < T) (hv : 0 ≤ V) :
    ∃ C N : ℝ, 0 < C ∧ 0 < N ∧
    ∀ {H : ℝ} (_ : 0 < H) (_ : N ≤ H) {σ : ℝ} {s q d : ℕ → ℝ} {m n : ℕ},
      Schedule B τ T V H σ s q d m n →
      exp (-(costSum s d m n / H^2) - 5/6 * log (H^3) - C) ≤
        ∫ x in paths s 0 (m+n) (Icc H (2*H)), density s q 0 x := by
  obtain ⟨c,N,hc,hn,k⟩ := lower B ht hT.le hv lane
  refine ⟨loss c T,N,loss_pos _ _,hn,?_⟩
  intro H hH hN σ s q d m n sched
  have a := k hH hN sched.mean m sched.first sched.wide s d m n sched.fit
    sched.time sched.last sched.variation
  rw [scaled_lane hH] at a
  exact (price hc hT hH sched.first sched.short _).trans
    (a.trans (sched.weaken measurableSet_Icc))

#print axioms Schedule.weaken
#print axioms price
#print axioms physical_lower
end AiryODE.Bend
