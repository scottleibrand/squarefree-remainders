import TripleTheta
namespace TripleCount
open Finset Real Filter Chebyshev
noncomputable section

def cell (a b : ℝ) := Nat.primesLE ⌊exp b⌋₊ \ Nat.primesLE ⌊exp a⌋₊
def recip (a b : ℝ) := ∑ p ∈ cell a b, (1:ℝ)/p

lemma cellSpec {p : ℕ} {a b : ℝ} (h : p ∈ cell a b) :
    p.Prime ∧ exp a < p ∧ (p:ℝ) ≤ exp b := by
  obtain ⟨hp,hq⟩ := mem_sdiff.mp h
  obtain ⟨l,r⟩ := Nat.mem_primesLE.mp hp
  exact ⟨r,lt_of_not_ge fun he => hq (Nat.mem_primesLE.mpr ⟨Nat.le_floor he,r⟩),
    (Nat.le_floor_iff (exp_pos b).le).mp l⟩

theorem thetaCell {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    a*exp a * recip a b ≤ theta (exp b) - theta (exp a) ∧
    theta (exp b) - theta (exp a) ≤ b*exp b * recip a b := by
  have sub : Nat.primesLE ⌊exp a⌋₊ ⊆ Nat.primesLE ⌊exp b⌋₊ := by
    intro i hi
    obtain ⟨l,r⟩ := Nat.mem_primesLE.mp hi
    exact Nat.mem_primesLE.mpr ⟨l.trans (Nat.floor_mono (exp_le_exp.mpr hab)),r⟩
  rw [theta_eq_theta_coe_floor (exp a), theta_eq_theta_coe_floor (exp b),
    theta_eq_sum_primesLE_log,theta_eq_sum_primesLE_log,← sum_sdiff_eq_sub sub,
    recip, mul_sum, mul_sum]
  have v (p) (hp : p ∈ cell a b) :
      a * exp a ≤ log p * p ∧ log p * p ≤ b * exp b := by
    obtain ⟨pr,l,r⟩ := cellSpec hp
    have pp : (0:ℝ) < p := (exp_pos a).trans l
    have t := log_le_log (exp_pos a) l.le
    have u := log_le_log pp r
    rw [log_exp] at t u
    exact ⟨mul_le_mul t l.le (exp_pos a).le (ha.trans t),
      mul_le_mul u r pp.le (ha.trans hab)⟩
  constructor
  · apply sum_le_sum
    intro p hp
    rw [← mul_div_assoc, mul_one,div_le_iff₀ ((exp_pos a).trans (cellSpec hp).2.1)]
    exact (v p hp).1
  · apply sum_le_sum
    intro p hp
    rw [← mul_div_assoc, mul_one,le_div_iff₀ ((exp_pos a).trans (cellSpec hp).2.1)]
    exact (v p hp).2

lemma expInc {a b d : ℝ} (e : b-a=d) :
    d * exp a ≤ exp b - exp a ∧ exp b - exp a ≤ d * exp b := by
  have l := mul_le_mul_of_nonneg_right (add_one_le_exp (b-a)) (exp_pos a).le
  have r := mul_le_mul_of_nonneg_right (add_one_le_exp (a-b)) (exp_pos b).le
  rw [←exp_add, sub_add_cancel] at l r
  subst d
  constructor <;> linarith

theorem strip {a b d : ℝ} (e : b-a=d) (hd : 0 < d) (hs : d ≤ 1/10)
    (ha : 1 ≤ a)
    (ea : |theta (exp a) - exp a| ≤ exp a*d^2)
    (eb : |theta (exp b) - exp b| ≤ exp b*d^2) :
    exp (-6*d) * log (b/a) ≤ recip a b ∧ recip a b ≤ exp (6*d) * log (b/a) := by
  have pa : 0 < a := by linarith
  have ab : a ≤ b := by linarith
  have pb := pa.trans_le ab
  have pos := exp_pos b
  have mono := exp_le_exp.mpr ab
  obtain ⟨u,v⟩ := thetaCell pa.le ab
  obtain ⟨l,r⟩ := expInc e
  have t : exp a ≥ (1-d)*exp b := by linarith
  have left : d*(1-3*d) ≤ b*recip a b := by
    apply le_of_mul_le_mul_right _ pos
    linarith only [v,l,(abs_le.mp ea).2,(abs_le.mp eb).1,
      mul_le_mul_of_nonneg_left t hd.le,mul_le_mul_of_nonneg_right mono (sq_nonneg d)]
  have right : a*recip a b ≤ d*exp (3*d) := by
    apply le_of_mul_le_mul_right _ (exp_pos a)
    have z : exp (3*d)*exp a = exp (2*d)*exp b := by rw [←exp_add,←exp_add];congr 1;linarith
    rw [mul_assoc d,z]
    linarith only [u,r,(abs_le.mp ea).1,(abs_le.mp eb).2,
      mul_le_mul_of_nonneg_right mono (sq_nonneg d),
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (add_one_le_exp (2*d)) pos.le) hd.le]
  have q : b * log (b/a) ≥ d := by
    have w := log_le_sub_one_of_pos (div_pos pa pb)
    rw [log_div pa.ne' pb.ne'] at w
    rw [log_div pb.ne' pa.ne']
    have j := mul_le_mul_of_nonneg_left w pb.le
    rw [mul_sub, mul_sub, mul_div_cancel₀ _ pb.ne'] at j
    linarith
  have j : a * log (b/a) ≤ d := by
    have w := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos pb pa)) pa.le
    rw [mul_sub,mul_div_cancel₀ _ pa.ne'] at w
    linarith
  have rat : b ≤ exp d * a := by
    nlinarith [mul_le_mul_of_nonneg_right (add_one_le_exp d) pa.le]
  constructor
  · have sl : exp (-5*d) ≤ 1-3*d := by
      rw [show -5*d = -(5*d) by ring,exp_neg,inv_le_iff_one_le_mul₀ (exp_pos _)]
      nlinarith [mul_le_mul_of_nonneg_left (add_one_le_exp (5*d)) (by linarith : 0 ≤ 1-3*d)]
    apply le_of_mul_le_mul_left _ pb
    calc
      _ ≤ (exp d*a)*(exp (-6*d)*log (b/a)) :=
        mul_le_mul_of_nonneg_right rat (mul_nonneg (exp_pos _).le (log_nonneg (by rw [le_div_iff₀ pa];linarith)))
      _ = exp (-5*d)*(a*log (b/a)) := by
        rw [show -5*d=d+ -6*d by ring,exp_add];ring
      _ ≤ exp (-5*d)*d := mul_le_mul_of_nonneg_left j (exp_pos _).le
      _ ≤ _ := by nlinarith
  · apply le_of_mul_le_mul_left _ pa
    calc
      _ ≤ d*exp (3*d) := right
      _ ≤ (b * log (b/a))*exp (3*d) := mul_le_mul_of_nonneg_right q (exp_pos _).le
      _ ≤ ((exp d*a)*log (b/a))*exp (3*d) := by
        gcongr
        exact log_nonneg (by rw [le_div_iff₀ pa];linarith)
      _ = a*(exp (4*d)*log (b/a)) := by rw [show 4*d=d+3*d by ring,exp_add];ring
      _ ≤ _ := by
        have := log_nonneg (show 1 ≤ b/a by rw [le_div_iff₀ pa];linarith)
        gcongr;linarith

/-- Uniform in all cells, including a resized last cell. -/
theorem cells : ∀ᶠ L : ℝ in atTop, ∀ a b d : ℝ, L^4 ≤ a → b-a=d →
    exp (-3*L)/2 ≤ d → d ≤ 2*exp (-3*L) →
    exp (-6*d) * log (b/a) ≤ recip a b ∧ recip a b ≤ exp (6*d) * log (b/a) := by
  filter_upwards [thetaError,eventually_ge_atTop 10] with L h hl
  intro a b d ha e lo hi
  have hd : 0 < d := lt_of_lt_of_le (by positivity) lo
  have le : 2 * exp (-8*L) ≤ d^2 := by
    apply le_trans _ (pow_le_pow_left₀ (by positivity) lo 2)
    rw [div_pow, sq, ←exp_add,show -3*L + -3*L = 2*L + -8*L by ring,exp_add]
    nlinarith [mul_le_mul_of_nonneg_right (show 8 ≤ exp (2*L) by
      linarith [add_one_le_exp (2*L)]) (exp_pos (-8*L)).le]
  have ds : d ≤ 1/10 := by
    apply hi.trans
    rw [neg_mul,exp_neg,←div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
    linarith [add_one_le_exp (3*L)]
  have one : 1 ≤ a := (one_le_pow₀ (by linarith : 1 ≤ L)).trans ha
  exact strip e hd ds one
    ((h a ha).trans (mul_le_mul_of_nonneg_left le (exp_pos _).le))
    ((h b (by linarith)).trans (mul_le_mul_of_nonneg_left le (exp_pos _).le))

/-- Repeated cells allowed. For T² draws with mesh ≤ 2/T³ the entire
multiplicative overhead is at most exp(12/T) in either direction. -/
theorem joint {ι : Type*} (S : Finset ι) (x y : ι → ℝ) (T : ℝ)
    (ht : 0 < T) (hc : (S.card:ℝ) ≤ T^2)
    (nx : ∀ i ∈ S, 0 ≤ x i) (ny : ∀ i ∈ S, 0 ≤ y i)
    (h : ∀ i ∈ S, x i ≤ exp (12/T^3)*y i) :
    ∏ i ∈ S, x i ≤ exp (12/T) * ∏ i ∈ S, y i := by
  apply (Finset.prod_le_prod₀ nx h).trans
  rw [prod_mul_distrib,prod_const,← exp_nat_mul]
  apply mul_le_mul_of_nonneg_right _ (prod_nonneg ny)
  rw [exp_le_exp]
  exact (mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ 12/T^3)).trans_eq (by field_simp)
end
end TripleCount
#print axioms TripleCount.cells
#print axioms TripleCount.joint
