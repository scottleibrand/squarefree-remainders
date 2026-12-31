import HardSlot
import BendExplicit
namespace TripleBend.Exact
open CapHistory Real Filter Tangent TripleCount
open scoped Topology
noncomputable section
variable {v η T w : ℝ}

def margin (v : ℝ) := (9867/10000 - v)/16
def refundRate (v : ℝ) := saving v/4
def fixedVisits (v η : ℝ) := unitCost v η * (2+gap + 1/refundRate v)

theorem fitEventually (h : RootRate v) :
    ∀ᶠ T : ℝ in atTop, Fit v (radial T) (margin v) := by
  have p : 0 < margin v := div_pos (sub_pos.mpr (TripleBend.ceiling h.pos h.eq)) (by norm_num)
  filter_upwards [ready h,radialLim.eventually (ge_mem_nhds (half_pos p))] with T f t
  exact ⟨f.bottom,by unfold margin;linarith,p,f.nn,f.small,t,by unfold margin;linarith [f.bottom]⟩

theorem visitsBound (h : RootRate v) (e : 0 < η) {m : ℝ} (p : 0 ≤ m) :
    visits v η m ≤ fixedVisits v η * exp (refundRate v*m) := by
  have a : 0 < refundRate v := div_pos (savePos h) (by norm_num)
  have b : 1 ≤ exp (refundRate v*m) := one_le_exp_iff.mpr (mul_nonneg a.le p)
  have u : m ≤ 1/refundRate v * exp (refundRate v*m) := by
    rw [one_div,inv_mul_eq_div,le_div_iff₀ a]
    linarith only [add_one_le_exp (refundRate v*m)]
  rw [visits,fixedVisits,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (unitPos v e).le
  linarith only [u,mul_le_mul_of_nonneg_left b (show 0 ≤ 2+gap by linarith [gapNN])]

lemma visitsNN (v : ℝ) (e : 0 < η) (m : ℕ) : 0 ≤ visits v η m :=
  mul_nonneg (unitPos v e).le (by have := gapNN;positivity)

def factor (w v η T : ℝ) (M : ℕ) :=
  fixedFee w CapHistory.slack (log T+M) * fixedVisits v η * exp (refundRate v*M)

lemma fee {N : ℕ} (h : RootRate v) (hw : 0 < w) (t : 1 ≤ T)
    (mid : Middle T N) (fit : Fit v (radial T) η) (M : ℕ) :
    tariff w M CapHistory.slack (8*η) 0 N * visits v η M ≤
      factor w v η T M * exp (-M/8) := by
  have l := tariffBound hw t mid M CapHistory.slack (fit.weak.trans fit.v1)
  have p := (exp_pos _).le.trans
    (tariffFloor hw (Nat.cast_nonneg M) CapHistory.slack (8*η) 0 N)
  refine (mul_le_mul l (visitsBound h fit.pos (Nat.cast_nonneg _)) (visitsNN v fit.pos M)
    (p.trans l)).trans_eq ?_
  unfold factor
  ring

lemma envelope (h : RootRate v) (t : 1 ≤ T) (e : 0 < η)
    {N K M : ℕ} (b : balanced N T K M)
    (u : radial T*(3*M+CapHistory.slack+1+log 3+startHeight T M) ≤ reserve T*(log T+M))
    (j : bendIndex v K ≤ N) (lo : T ≤ 50*↑(N-bendIndex v K))
    (hi : ((N-bendIndex v K:ℕ):ℝ) ≤ 2*T) :
    tiltEnvelope v η (radial T) T (level (rates v K) (startHeight T M) (bendIndex v K))
      (N-bendIndex v K) ≤ 64/η/√T * exp (laneCost v T (reserve T) K M) := by
  rw [tiltEnvelope,mul_right_comm]
  refine mul_le_mul ?_ (exp_le_exp.mpr (exponentBound h t b u j hi)) (exp_pos _).le
    (by positivity)
  have tp := zero_lt_one.trans_le t
  have p : 0 < ((N-bendIndex v K:ℕ):ℝ) := by linarith
  have c : √T ≤ 8*√((N-bendIndex v K:ℕ):ℝ) := by
    nlinarith only [sq_sqrt tp.le,sq_sqrt p.le,lo,tp,sqrt_nonneg ((N-bendIndex v K:ℕ):ℝ)]
  have z := sqrt_pos.mpr p
  field_simp
  linarith
end
end TripleBend.Exact
#print axioms TripleBend.Exact.fitEventually
#print axioms TripleBend.Exact.fee
#print axioms TripleBend.Exact.envelope
