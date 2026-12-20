import BranchDensity

/-! An entirely discrete inverse estimate. With r = floor(log₂ floor(log₂ X)),
the exponent is proportional to r²/(1+floor(log₂ r)). -/
namespace ShiftGap.Branch
open Filter Real
open scoped Topology
noncomputable section

def saving (r : ℕ) := r^2 / (524288*(Nat.log 2 r + 1))
def param (r : ℕ) := r / (128*(Nat.log 2 r + 1))

theorem tower {u : ℕ} (hu : 3 ≤ u) :
    start u ≤ 2^(u^(101*u)) := by
  have pu : 0 < u := by omega
  have h : (200*u+4*u^2)*u ≤ WeightedGap.gap u := by
    have big : 204 ≤ u^7 := le_trans (by decide : 204 ≤ 3^7) (Nat.pow_le_pow_left hu 7)
    calc
      _ ≤ 204 * u^3 := by nlinarith [Nat.pow_le_pow_right pu (by decide : 2 ≤ 3)]
      _ ≤ u^7*u^3 := Nat.mul_le_mul_right _ big
      _ = u^10 := (pow_add ..).symm
      _ ≤ _ := Nat.pow_le_pow_right pu (by omega)
  have poly : (cutoff u * limit u)^2 ≤ 2^WeightedGap.gap u := by
    calc
      _ = u^((100*u+u^2+u^2)*2) := by
        unfold cutoff WeightedGap.gap limit
        rw [← pow_add,← pow_add,← pow_mul]
      _ ≤ (2^u)^((100*u+u^2+u^2)*2) :=
        Nat.pow_le_pow_left (Nat.lt_pow_self (by decide : 1 < (2:ℕ))).le _
      _ ≤ _ := by
        rw [← pow_mul]
        apply Nat.pow_le_pow_right (by decide)
        exact (show u*((100*u+u^2+u^2)*2) = (200*u+4*u^2)*u by ring).trans_le h
  calc
    _ ≤ (2:ℕ)^WeightedGap.gap u * 2^WeightedGap.gap u :=
      Nat.mul_le_mul_right _ poly
    _ ≤ _ := by
      rw [← pow_add]
      apply Nat.pow_le_pow_right (by decide)
      rw [show 101*u=100*u+u by omega,pow_add]
      have ub : 2 ≤ u^u := by
        have := Nat.le_self_pow pu.ne' u
        omega
      unfold WeightedGap.gap
      simpa only [Nat.mul_two] using Nat.mul_le_mul_left (u^(100*u)) ub

theorem log_linear {m : ℕ} (hm : 32 ≤ m) : (256*(m+1))^2 ≤ 2^m := by
  induction m,hm using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    rw [pow_succ]
    exact (show (256*(m+1+1))^2 ≤ (256*(m+1))^2*2 by nlinarith).trans
      (Nat.mul_le_mul_right _ ih)

theorem param_range {r : ℕ} (hr : 2^32 ≤ r) :
    3 ≤ param r ∧ param r ≤ r ∧ r ≤ param r ^ 2 ∧
    4*saving r ≤ Nat.log 2 r * param r ^ 2 := by
  let m := Nat.log 2 r
  let u := param r
  have hm : 32 ≤ m := Nat.le_log_of_pow_le (by decide) hr
  have rp : 0 < r := by omega
  have big : (256*(m+1))^2 ≤ r := (log_linear hm).trans (Nat.pow_log_le_self 2 rp.ne')
  have large : 256*(m+1) ≤ u := by
    apply (Nat.le_div_iff_mul_le (by positivity : 0 < 128*(m+1))).mpr
    exact le_trans (by rw [pow_two];exact Nat.mul_le_mul_left _ (by omega)) big
  have up : r ≤ 256*(m+1)*u := by
    have lt : r < u*(128*(m+1)) + 128*(m+1) := Nat.lt_div_mul_add (by positivity)
    have l := Nat.le_mul_of_pos_left (128*(m+1)) (by omega : 0 < u)
    nlinarith
  have sq : r ≤ u^2 := up.trans (by rw [pow_two];exact Nat.mul_le_mul_right _ large)
  refine ⟨by change 3 ≤ u;omega,Nat.div_le_self ..,sq,?_⟩
  have cost : saving r * (524288*(m+1)) ≤ r^2 := Nat.div_mul_le_self _ _
  apply le_of_mul_le_mul_right _ (show 0 < 524288*(m+1) by positivity)
  calc
    _ ≤ 4*r^2 := by rw [mul_assoc];exact Nat.mul_le_mul_left _ cost
    _ ≤ 4*(256*(m+1)*u)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left up _)
    _ = 262144*(m+1)*u^2*(m+1) := by ring
    _ ≤ 262144*(2*m)*u^2*(m+1) := by gcongr;omega
    _ = _ := by change _ = m*u^2*(524288*(m+1));ring

theorem invert_start {r : ℕ} (hr : 2^32 ≤ r) :
    start (param r) ≤ 2^(2^r) := by
  obtain ⟨hu,small,_,_⟩ := param_range hr
  have h := Nat.lt_pow_succ_log_self (by decide : 1 < (2:ℕ)) r
  have size : 128*(Nat.log 2 r+1) * param r ≤ r := Nat.mul_div_le _ _
  apply le_trans (tower hu)
  apply Nat.pow_le_pow_right (by decide)
  calc
    _ ≤ (2^(Nat.log 2 r+1))^(101*param r) := Nat.pow_le_pow_left (small.trans h.le) _
    _ ≤ _ := by
      rw [← pow_mul]
      apply Nat.pow_le_pow_right (by decide)
      nlinarith

theorem invert_error {r : ℕ} (hr : 2^32 ≤ r) :
    error (param r) ≤ 4/(2:ℝ)^saving r := by
  obtain ⟨hu,_,sq,save⟩ := param_range hr
  let u := param r
  have p : 0 < u := by exact lt_of_lt_of_le (by decide) hu
  have rp : 0 < r := by omega
  have le : (2^(saving r):ℕ)^2 ≤ limit u := by
    apply (Nat.pow_le_pow_iff_left (by decide : (2:ℕ) ≠ 0)).mp
    calc
      _ = (2:ℕ)^(4*saving r) := by rw [← pow_mul,← pow_mul];congr 1;ring
      _ ≤ (2^(Nat.log 2 r))^(u^2) := by rw [← pow_mul];exact Nat.pow_le_pow_right (by decide) save
      _ ≤ (u^2)^(u^2) := Nat.pow_le_pow_left ((Nat.pow_log_le_self 2 rp.ne').trans sq) _
      _ = _ := by rw [limit,← pow_mul,← pow_mul,Nat.mul_comm]
  have rt : (2:ℝ)^saving r ≤ √(limit u:ℝ) :=
    (le_sqrt (by positivity) (by positivity)).mpr (by exact_mod_cast le)
  exact div_le_div_of_nonneg_left (by norm_num) (by positivity) rt

theorem depth_size {X : ℕ} (r : ℕ) (eq : depth X = r) (hr : 2^32 ≤ r) :
    2^(2^r) ≤ X := by
  subst r
  have hp : 0 < Nat.log 2 X := lt_of_lt_of_le (lt_of_lt_of_le (by decide) hr)
    (Nat.log_le_self ..)
  have hx := hp.trans_le (Nat.log_le_self 2 X)
  exact (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (Nat.pow_log_le_self 2 hp.ne')).trans
    (Nat.pow_log_le_self 2 hx.ne')

theorem density_rate : ∃ d : ℝ, ∀ F, Family F True →
    Tendsto (rate F) atTop (𝓝 d) ∧
    ∀ X : ℕ, 2^32 ≤ depth X → |rate F X - d| ≤ 4/(2:ℝ)^saving (depth X) := by
  obtain ⟨d,hd⟩ := common_density
  refine ⟨d,fun F hf => ⟨(hd F hf).1,?_⟩⟩
  intro X hr
  exact ((hd F hf).2 _ (param_range hr).1 X ((invert_start hr).trans
    (depth_size _ rfl hr))).trans (invert_error hr)

theorem residual_fast (X : ℕ) (hr : 2^32 ≤ depth X) :
    rate Residual X ≤ 4/(2:ℝ)^saving (depth X) :=
  (explicit_residual (param_range hr).1 ((invert_start hr).trans
    (depth_size _ rfl hr))).trans (invert_error hr)

end
end ShiftGap.Branch
