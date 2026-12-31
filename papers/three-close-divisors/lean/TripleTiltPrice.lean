import TripleReference
namespace TripleCount
open Real Finset MeasureTheory TripleEntropy
noncomputable section

lemma lastNode {v : ℝ} (hv : 0 < v) (K : ℕ) (hk : 0 < K) :
    node K (bendIndex v K) ≤ TripleEntropy.join v := by
  have h : 0 < hinge v := sub_pos.mpr (exp_lt_one_iff.mpr (by simp [hv]))
  have kp : (0:ℝ) < K := by positivity
  have eq : TripleEntropy.join v = 1/hinge v := by simp [TripleEntropy.join,hinge]
  rw [eq,node,div_le_div_iff₀ kp h,one_mul]
  exact (le_div_iff₀ h).mp (Nat.floor_le (div_nonneg kp.le h.le))

theorem profileSum {v : ℝ} (hv : 0 < v) (eq : equation v = 0) {K r : ℕ}
    (hk : 0 < K) (hj : r = bendIndex v K) :
    (∑ i ∈ range r, loss v (reference K i)) ≤ K*profile v := by
  have c := energyCont hv
  have b := sum_le_sum (s:=range r) fun i _ => (cellEnergy hv hk i).2
  rw [←mul_sum,intervalIntegral.sum_integral_adjacent_intervals
    (a:=node K) (fun i _ => c.intervalIntegrable _ _),show node K 0 = 0 by simp [node]] at b
  rw [←energyProfile hv eq]
  refine b.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg K))
  refine intervalIntegral.integral_mono_interval le_rfl (by unfold node;positivity)
    (by rw [hj];exact lastNode hv K hk) (ae_of_all _ fun x => ?_) (c.intervalIntegrable _ _)
  change 0 ≤ loss v (flatBend x)
  unfold loss
  exact sub_nonneg.mpr (log_le_sub_one_of_pos (mul_pos hv (bendPos x)))

def leadingCost (v : ℝ) := 1-v+log v/log 3

theorem balanceLower {v t W : ℝ} {n K : ℕ} (hv : v ∈ Set.Ioo (1/log 3) 1)
    (eq : equation v=0) (round : t+log (3/2)*K-W ≤ log 3*n) :
    -leadingCost v*t + log v/log 3*W ≤ -(1-v)*t - n*log v - K*profile v := by
  have g := gp0
  have vp : 0 < v := lt_trans (by positivity : 0 < 1/log 3) hv.1
  have prof : profile v = -(log (3/2)*log v/log 3) := by
    rw [profile_eq vp eq]
    unfold equation at eq
    linarith
  have sign : log v/log 3 ≤ 0 := div_nonpos_of_nonpos_of_nonneg
    (log_nonpos vp.le hv.2.le) g.le
  have z := mul_le_mul_of_nonpos_left round sign
  rw [prof,leadingCost]
  field_simp at z ⊢
  linarith only [z]

theorem priceFloor {v t ε W L₀ : ℝ} (hv : v ∈ Set.Ioo (1/log 3) 1)
    (eq : equation v = 0) {r j K k : ℕ} (hk : 0 < K) (hj : r = bendIndex v K)
    (round : t+log (3/2)*K-W ≤ log 3*(r+k:ℕ))
    (d z : ℕ → ℝ) (jr : j ≤ r) (pd : ∀ i < r, 0 < d i)
    (step : ∀ i < r, reference K i - d i = z (i+1)-z i)
    (initial : z 0 = 0) (peak : z j = L₀/2) (last : z r = 0)
    (early : ∀ i < j, ((d i)⁻¹-(1/log 3+ε))*(reference K i-d i) ≤ 0)
    (late : ∀ i ∈ Ico j r, ((d i)⁻¹-(v-ε))*(reference K i-d i) ≤ 0) :
    -leadingCost v*t + (refund v-ε)*L₀ + log v/log 3*W - v ≤ prefixCost v t d r k := by
  have g := gp0
  have vp : 0 < v := lt_trans (by positivity : 0 < 1/log 3) hv.1
  have a := refunded vp (reference K) d z jr
    (fun i hi => ⟨(cellEnergy vp hk i).1,pd i hi⟩) step initial peak last early late
  have b := balanceLower hv eq round
  push_cast at b
  unfold prefixCost tiltCost
  unfold logStep at a
  linarith only [a,b,profileSum vp eq hk hj]

end
end TripleCount
#print axioms TripleCount.profileSum
#print axioms TripleCount.priceFloor

namespace TripleCount
open Real Filter TripleEntropy Finset

theorem priceLimit {v ε : ℝ} (hv : v ∈ Set.Ioo (1/log 3) 1) (eq : equation v = 0)
    (pe : 0 < ε) (W : ℝ) :
    ∀ᶠ N : ℕ in atTop, ∀ r j K k : ℕ, 0 < K → r = bendIndex v K →
    duration N+log (3/2)*K-W ≤ log 3*(r+k:ℕ) →
    ∀ d z : ℕ → ℝ, j ≤ r → (∀ i < r, 0 < d i) →
    (∀ i < r, reference K i-d i = z (i+1)-z i) →
    z 0 = 0 → z j = L N/2 → z r = 0 →
    (∀ i < j, ((d i)⁻¹-(1/log 3+ε/2))*(reference K i-d i) ≤ 0) →
    (∀ i ∈ Ico j r, ((d i)⁻¹-(v-ε/2))*(reference K i-d i) ≤ 0) →
    startPrice (leadingCost v) v ε N ≤ prefixCost v (duration N) d r k := by
  have g := gp0
  have vp : 0 < v := lt_trans (by positivity : 0 < 1/log 3) hv.1
  have b : 0 ≤ leadingCost v := by
    have a := log_le_sub_one_of_pos (inv_pos.mpr vp)
    rw [log_inv] at a
    have low : v⁻¹ < log 3 := by rw [←one_div,div_lt_iff₀ vp,mul_comm];exact (div_lt_iff₀ g).mp hv.1
    unfold leadingCost
    rw [←neg_le_iff_add_nonneg,←neg_div,div_le_iff₀ g]
    linarith only [mul_lt_mul_of_pos_right low (sub_pos.mpr hv.2),a,mul_inv_cancel₀ vp.ne']
  filter_upwards [lLimit.eventually (eventually_ge_atTop 1),
    lLimit.eventually (eventually_ge_atTop ((v - log v/log 3*W)/(ε/2)))] with N l h
  intro r j K k hk hj round d z jr pd step i p t early late
  refine le_trans ?_ (priceFloor hv eq hk hj round d z jr pd step i p t early late)
  have pos : 0 ≤ start N := mul_nonneg (by norm_num) (log_nonneg l)
  unfold duration startPrice
  linarith only [mul_nonneg b pos,(div_le_iff₀ (half_pos pe)).mp h]
end TripleCount
#print axioms TripleCount.priceLimit
