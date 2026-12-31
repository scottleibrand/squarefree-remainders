import HardTime
import FineJoint
namespace TripleCount.Endpoint.Sharp
open Filter Real TripleBend
noncomputable section
variable {v A P : ℝ}

/-- The net polynomial loss in log T can be supplied by any proof of
the central time estimate. The arithmetic transfer preserves its degree. -/
def timeBound (v P : ℝ) :=
  ∀ w : ℝ, 0 < w → ∃ G : ℝ, ∀ᶠ T : ℝ in atTop,
    ∃ (q : CapHistory.Slope) (r : CapHistory.Schedule),
      CapHistory.centerPrice T 0 w q r ≤ exp (-TripleBend.charge v T + P*log (log T) + G)

lemma twoTails (h : RootRate v) (hp : 0 ≤ P) {y G w : ℝ} {q : CapHistory.Slope} {r : CapHistory.Schedule}
    (t : 0 < y) (g : 1 ≤ log y) (b : 1 ≤ log (log y))
    (p : TripleBend.charge v (log (2*y)) ≤ log (2*y) / 400)
    (u : CapHistory.centerPrice (log (2*y)) 0 w q r ≤
      exp (-TripleBend.charge v (log (2*y)) + P*log (log (log (2*y))) + G)) :
    CapHistory.centerPrice (log (2*y)) 0 w q r + 2 * exp (-(log (2*y))/400) ≤
      3 * exp (-TripleBend.charge v (log y) + P*log (log (log y)) + (P+|G|)) := by
  have j := zero_lt_one.trans_le g
  have a : log y ≤ log (2*y) := log_le_log t (by linarith)
  have e : log (2*y) ≤ log y+1 := by
    rw [log_mul (by norm_num) t.ne'];linarith [log_two_lt_d9]
  have d := logStep g a e
  have l := logStep b d.1 d.2
  have m := CapHistory.chargeMono (leadingPositive h).le (airyNonneg h) (powerPos h).le j a
  let z := -TripleBend.charge v (log y) + P*log (log (log y)) + (P+|G|)
  have i : CapHistory.centerPrice (log (2*y)) 0 w q r ≤ exp z := by
    apply u.trans
    apply exp_le_exp.mpr
    unfold z TripleBend.charge
    linarith only [m,mul_le_mul_of_nonneg_left l.2 hp,le_abs_self G]
  have x : exp (-(log (2*y))/400) ≤ exp z := by
    apply exp_le_exp.mpr
    unfold z TripleBend.charge
    unfold TripleBend.charge at p
    linarith only [m,p,hp,mul_nonneg hp (log_nonneg b),abs_nonneg G]
  linarith only [i,x]

theorem preciseInteger (h : RootRate v) (hp : 0 ≤ P) (ha : 1 < A) (centres : timeBound v P) :
    ∃ C : ℝ, ∀ᶠ N : ℕ in atTop, ((exceptions A N).card:ℝ) ≤
      exp (target v N + P*log (L N) + C) := by
  obtain ⟨K,k,boxes⟩ := upperBoxes ha
  have width := half_pos (log_pos ha)
  obtain ⟨G,cent⟩ := centres _ (show 0 < log A/2/5 by positivity)
  let U := fun n : ℕ => log (2*log n)
  have μ : Tendsto U atTop atTop := tendsto_log_atTop.comp
    (logLimit.const_mul_atTop (show (0:ℝ) < 2 by norm_num))
  refine ⟨(P+|G|)+(log (6*K)+3/2),?_⟩
  filter_upwards [boxes,μ.eventually cent,
    μ.eventually (CapHistory.tailAbsorbed (leadingSmall h.pos h.eq) (airyCost v) (powerTerm v)),
    μ.eventually (eventually_ge_atTop 10),tLimit.eventually (eventually_ge_atTop 1),
    lLimit.eventually (eventually_ge_atTop 1),logLimit.eventually (eventually_ge_atTop 1),
    eventually_gt_atTop 0] with N bx c ta big g b t nn
  have hn : (0:ℝ) < N := by exact_mod_cast nn
  have hg := zero_lt_one.trans_le t
  obtain ⟨q,r,y⟩ := c
  obtain ⟨P,a,z,F,fam,up⟩ := bx
  have m := twoTails h hp hg g b ta y
  have u := CapHistory.boxesBound (le_refl (1:ℝ))
    (by linarith : 1 ≤ 2*log N) big (by rw [log_one];unfold U at big;linarith)
    (show 0 < log A/2/5 by positivity) (by linarith) q r fam
  rw [log_one] at u
  have j := u.trans (mul_le_mul_of_nonneg_left m (by positivity))
  have e := pullCount k hn hg (up.trans (mul_le_mul_of_nonneg_left j (by positivity)))
  refine e.trans_eq ?_
  rw [targetNat]
  unfold TripleBend.charge CapHistory.tripleCost price T L
  simp only [T,powerTerm,polynomial,refund]
  congr 1;ring
theorem tightLog (h : RootRate v) (hp : 0 ≤ P) (ha : 1 < A) (centres : timeBound v P) :
    ∃ C : ℝ, ∀ᶠ x : ℝ in atTop, count A x ≤
      exp (target v x + P * log (log (time x)) + C) := by
  obtain ⟨C,cut⟩ := preciseInteger h hp ha centres
  have f : Tendsto (fun x : ℝ => ⌊x⌋₊) atTop atTop := tendsto_nat_floor_atTop
  refine ⟨loss v + C,?_⟩
  filter_upwards [f.eventually cut,f.eventually (lLimit.eventually (eventually_gt_atTop 0)),
    floorCost h] with x b p u
  refine b.trans (exp_le_exp.mpr ?_)
  have q := log_le_log (show 0 < L ⌊x⌋₊ from p) u.1
  linarith only [mul_le_mul_of_nonneg_left q hp,(abs_le.mp u.2).1]

theorem five (h : RootRate v) : timeBound v 5 :=
  fun _ hw => TripleBend.Exact.timeTight h hw

end
end TripleCount.Endpoint.Sharp
#print axioms TripleCount.Endpoint.Sharp.five
#print axioms TripleCount.Endpoint.Sharp.tightLog
