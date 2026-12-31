import RealJoint
import BendExplicit
namespace TripleCount.Endpoint
open Filter Real TripleBend
noncomputable section
variable {v A : ℝ}

lemma twoTails (h : RootRate v) {y G w : ℝ} {q : CapHistory.Slope} {r : CapHistory.Schedule}
    (t : 0 < y) (g : 1 ≤ log y) (b : 1 ≤ log (log y))
    (p : TripleBend.charge v (log (2*y)) ≤ log (2*y) / 400)
    (u : CapHistory.centerPrice (log (2*y)) 0 w q r ≤
      exp (-TripleBend.charge v (log (2*y)) + 14*log (log (log (2*y))) + G)) :
    CapHistory.centerPrice (log (2*y)) 0 w q r + 2 * exp (-(log (2*y))/400) ≤
      3 * exp (-TripleBend.charge v (log y) + 14*log (log (log y)) + (14+|G|)) := by
  have j := zero_lt_one.trans_le g
  have a : log y ≤ log (2*y) := log_le_log t (by linarith)
  have e : log (2*y) ≤ log y+1 := by
    rw [log_mul (by norm_num) t.ne'];linarith [log_two_lt_d9]
  have d := logStep g a e
  have l := logStep b d.1 d.2
  have m := CapHistory.chargeMono (leadingPositive h).le (airyNonneg h) (powerPos h).le j a
  let z := -TripleBend.charge v (log y) + 14*log (log (log y)) + (14+|G|)
  have i : CapHistory.centerPrice (log (2*y)) 0 w q r ≤ exp z := by
    apply u.trans
    apply exp_le_exp.mpr
    unfold z TripleBend.charge
    linarith only [m,l.2,le_abs_self G]
  have x : exp (-(log (2*y))/400) ≤ exp z := by
    apply exp_le_exp.mpr
    unfold z TripleBend.charge
    unfold TripleBend.charge at p
    linarith only [m,p,log_nonneg b,abs_nonneg G]
  linarith only [i,x]

lemma pullCount {X K N P : ℝ} (hK : 0 < K) (hn : 0 < N) (hg : 0 < log N)
    (up : X*log N ≤ K*N*(2*log N * exp (3/2) * (3*exp P))) :
    X ≤ exp (log N + P + (log (6*K) + 3/2)) := by
  apply le_of_mul_le_mul_right _ hg
  refine up.trans_eq ?_
  rw [exp_add,exp_add (log N),exp_add (log (6*K)),exp_log hn,exp_log (by positivity : 0 < 6*K)]
  ring

theorem preciseInteger (h : RootRate v) (ha : 1 < A) :
    ∃ C : ℝ, ∀ᶠ N : ℕ in atTop, ((exceptions A N).card:ℝ) ≤
      exp (target v N + 14*log (L N) + C) := by
  obtain ⟨K,k,boxes⟩ := upperBoxes ha
  have width := half_pos (log_pos ha)
  obtain ⟨G,cent⟩ := timeTight h (show 0 < log A/2/5 by positivity)
  let U := fun n : ℕ => log (2*log n)
  have μ : Tendsto U atTop atTop := tendsto_log_atTop.comp
    (logLimit.const_mul_atTop (show (0:ℝ) < 2 by norm_num))
  refine ⟨(14+|G|)+(log (6*K)+3/2),?_⟩
  filter_upwards [boxes,μ.eventually cent,
    μ.eventually (CapHistory.tailAbsorbed (leadingSmall h.pos h.eq) (airyCost v) (powerTerm v)),
    μ.eventually (eventually_ge_atTop 10),tLimit.eventually (eventually_ge_atTop 1),
    lLimit.eventually (eventually_ge_atTop 1),logLimit.eventually (eventually_ge_atTop 1),
    eventually_gt_atTop 0] with N bx c ta big g b t nn
  have hn : (0:ℝ) < N := by exact_mod_cast nn
  have hg := zero_lt_one.trans_le t
  obtain ⟨q,r,y⟩ := c
  obtain ⟨P,a,z,F,fam,up⟩ := bx
  have m := twoTails h hg g b ta y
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

end
end TripleCount.Endpoint
#print axioms TripleCount.Endpoint.preciseInteger
