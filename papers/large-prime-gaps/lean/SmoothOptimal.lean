import SmoothChoice

namespace Protected.Plant
open Finset Real Filter
open scoped Topology
noncomputable section

theorem examples {c : ℝ} (lc : 1/log 2 < c) :
    ∀ᶠ y : ℕ in atTop, ∃ v, result y v ∧ exp (-(c*log (log y)) * log y) ≤ v := by
  obtain ⟨D,dl,dc⟩ := exists_between lc
  have l2 : 0 < log 2 := by linarith [Moment.two_log]
  have pd := (show 0 < 1/log 2 by positivity).trans dl
  filter_upwards [choose (β := 0) le_rfl pd (by linarith [(div_lt_iff₀ l2).mp dl]) dc]
    with y h
  obtain ⟨k,q,hq,gt,free',room,b⟩ := h
  simp only [zero_mul,exp_zero,Nat.floor_one,mul_one] at room
  obtain ⟨v,ok,vb⟩ := wrap hq gt.le room free'
  refine ⟨v,ok,le_trans ?_ vb⟩
  have t := Real.exp_le_exp.mpr (neg_le_neg b)
  rw [exp_neg (log _),exp_log (Nat.cast_pos.mpr (base_pos k)),←neg_mul] at t
  exact t

theorem lower {c : ℝ} (lc : 1/log 2 < c) :
    ∀ᶠ y : ℕ in atTop, exp (-(c*log (log y)) * log y) ≤ maximum y := by
  filter_upwards [examples lc] with y h
  obtain ⟨v,ok,lo⟩ := h
  exact lo.trans (le_csSup (upper y) ok)

theorem surround {c : ℝ} (pc : 0 < c) (lc : c < 1/log 2) :
    ∀ᶠ y : ℕ in atTop, 0 < maximum y ∧ maximum y ≤ exp (-(c*log (log y)) * log y) := by
  have l2 : 0 < log 2 := by linarith [Moment.two_log]
  filter_upwards [examples (show 1/log 2 < 1/log 2+1 by linarith),
    Moment.distinct pc ((lt_div_iff₀ l2).mp lc)] with y h low
  obtain ⟨v,ok,pos⟩ := h
  refine ⟨lt_of_lt_of_le ((exp_pos _).trans_le pos) (le_csSup (upper y) ok),
    csSup_le ⟨v,ok⟩ ?_⟩
  rintro _ ⟨F,a,H,hH,g,per,rfl⟩
  rw [div_le_iff₀ (Nat.cast_pos.mpr hH),mul_comm]
  exact low _ _ _ g.1 per g.2.1

/-- The supremal fraction still to be covered after processing all rows
supported on primes strictly below y. The optimization is over finite minimal
distinct covers, and no upper bound on their moduli is imposed. -/
theorem optimal :
    Tendsto (fun y : ℕ => -log (maximum y) / (log (log y) * log y))
      atTop (𝓝 (1/log 2)) := by
  have l2 : 0 < log 2 := by linarith [Moment.two_log]
  have pos : 0 < 1/log 2 := by positivity
  apply tendsto_order.mpr
  constructor
  · intro b lb
    obtain ⟨c,bc,cl⟩ := exists_between (max_lt lb pos)
    obtain ⟨lt,cp⟩ := max_lt_iff.mp bc
    filter_upwards [surround cp cl,Moment.ll.eventually (eventually_gt_atTop 0),
      eventually_ge_atTop 2] with y h l y2
    have g := log_pos (Nat.one_lt_cast.mpr y2 : (1:ℝ)<y)
    have cmp := log_le_log h.1 h.2
    rw [log_exp] at cmp
    refine lt.trans_le ((le_div_iff₀ (mul_pos l g)).mpr ?_)
    linarith
  intro b lb
  obtain ⟨c,cl,bc⟩ := exists_between lb
  filter_upwards [lower cl,Moment.ll.eventually (eventually_gt_atTop 0),
    eventually_ge_atTop 2] with y h l y2
  have g := log_pos (Nat.one_lt_cast.mpr y2 : (1:ℝ)<y)
  have cmp := log_le_log (exp_pos _) h
  rw [log_exp] at cmp
  refine lt_of_le_of_lt ((div_le_iff₀ (mul_pos l g)).mpr ?_) bc
  linarith

#print axioms examples
#print axioms optimal
end
end Protected.Plant
