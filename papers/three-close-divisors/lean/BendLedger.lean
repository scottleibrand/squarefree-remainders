import BendBill
namespace TripleBend
open Classical Real Filter CapHistory TripleCount Tangent
noncomputable section

lemma billProduct {O X L G W R m b B D F t : ℝ}
    (ot : 0 ≤ O) (gt : 0 ≤ G) (wt : 0 ≤ W) (rt : 0 ≤ R) (tt : 0 < t)
    (o : O ≤ X * exp (-m/8)) (g : G ≤ R/t*exp D) (w : W ≤ exp F)
    (u : X*R*exp 25 ≤ exp b) (v : L - m/8 + D + F + b ≤ B + 25) :
    O * (exp L * G * W) ≤ exp B / t := by
  refine (mul_le_mul o (mul_le_mul (mul_le_mul_of_nonneg_left g (exp_pos _).le) w wt
    (by positivity)) (by positivity) (ot.trans o)).trans ?_
  calc
    _ = (X*R*exp 25)*exp (L - m/8 + D + F - 25)/t := by
      rw [mul_assoc (X*R),←exp_add, show 25 + (L - m / 8 + D + F - 25) =
        L + (-m/8) + D + F by ring,exp_add,exp_add,exp_add]
      ring
    _ ≤ exp b*exp (L - m/8 + D + F - 25)/t :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right u (exp_pos _).le) tt.le
    _ ≤ exp B/t := by
      rw [←exp_add]
      exact div_le_div_of_nonneg_right (exp_le_exp.mpr (by linarith)) tt.le

variable {v C : ℝ}

lemma ratesPos (h : RootRate v) (K i : ℕ) : 0 < rates v K i :=
  (one_div_pos.mpr (log_pos (by norm_num : (1:ℝ) < 3))).trans_le (rateLow h K i)

theorem ledger (h : RootRate v) (wq : walkGoal v C) :
    cellGoal (leadingCost v) C (powerTerm v) := by
  intro w hw
  have d := positiveDrift h
  have f := savePos h
  refine ⟨drift v/2, saving v/2, half_pos d, half_pos f, ?_⟩
  intro ε he
  let a := min (ε/4) (saving v/8)
  have ha : 0 < a := by unfold a; positivity
  have ia : 3*a ≤ ε := by linarith [show a ≤ ε/4 from min_le_left _ _]
  have ib : 3*a ≤ saving v/2 := by linarith [show a ≤ saving v/8 from min_le_right _ _]
  filter_upwards [ready h,slackSmall ha,overheadPaid hw ha,wq a ha,eventually_ge_atTop (1:ℝ),
    tendsto_log_atTop.eventually (eventually_ge_atTop 1)] with T fit sh op wa t z
  have tp := zero_lt_one.trans_le t
  refine ⟨h.slope,fit.schedule,drift v/2/√T*(centre v*T),?_⟩
  intro N mid i hi
  have b : balanced N T i.1.val i.2.val := (Finset.mem_filter.mp hi).2
  have j := horizonEarly h.slope.lo h.slope.hi mid.large (Nat.le_of_lt_succ i.1.isLt)
  have eq : horizon h.slope.s i.1 = bendIndex v i.1 := cutExact v i.1
  rw [eq] at j
  obtain ⟨k,lo,up⟩ := slotRange h mid i
  have chart' := chart h fit t k i.2.val
  rw [←eq] at chart'
  refine (slotPrice mid h.slope fit hw i chart').trans ?_
  rw [eq,slotBill h tp,walkPrice]
  have p := fit.pos
  have l : 0 < log T := by linarith
  apply billProduct _ _ (walkNN (ratesPos h i.1) _ _ _ _) (by positivity)
    (sqrt_pos.mpr tp) (overheadBound hw t z mid i.2 CapHistory.slack)
    (envelopeBound h t z b (sh i.2) j.le lo up)
    (wa i.1 i.2 k) (op i.2) (billTotal h t ia ib C b)
  · have r := (exp_pos _).le.trans
      (tariffFloor hw (Nat.cast_nonneg i.2.val) CapHistory.slack (8*soften T) 0 N)
    have e := secondPos p
    have an := startPos t i.2.val
    unfold overhead tabFactor;positivity
  · unfold tiltEnvelope; positivity

theorem clocksFromWalk (h : RootRate v) (wq : walkGoal v C) :
    TimeGoal (leadingCost v) C (powerTerm v) := clocks (ledger h wq)

end
end TripleBend
#print axioms TripleBend.clocksFromWalk
