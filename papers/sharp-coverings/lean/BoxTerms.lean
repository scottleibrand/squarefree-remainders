import BoxSlope
import BoxEuler
import BoxPrimes

namespace Protected
open Real Finset
noncomputable section

def block (b s : ℝ) (p : ℕ) := (1 - rate b (2*s) p)⁻¹ ^ 6
def launch (b s : ℝ) (q : ℕ) := rate b s q * (1-rate b s q)⁻¹
def decay (b : ℝ) := b - log 3 / 2

lemma Budget.decay_pos {b : ℝ} (hb : Budget b) : 0 < decay b := sub_pos.mpr hb.lb

lemma block_pos {p : ℕ} {b s : ℝ} (hb : Budget b) (hp : 3 ≤ p)
    (hs : 0 < s) (hs' : 4*s ≤ 1) : 0 < block b s p := by
  have h := sub_pos.mpr (rate_lt hb hp (show 0 < 2*s by positivity) (by linarith))
  unfold block
  positivity

lemma launch_pos {p : ℕ} {b s : ℝ} (hb : Budget b) (hp : 3 ≤ p)
    (hs : 0 < s) (hs' : 4*s ≤ 1) : 0 < launch b s p := by
  have h := sub_pos.mpr (rate_lt hb hp hs (by linarith))
  exact mul_pos (rate_pos ..) (inv_pos.mpr h)

lemma log_discount {u : ℝ} (hu : 0 ≤ u) (lt : u ≤ 3/4) : -log (1-u) ≤ 4*u := by
  have g : 0 < 1-u := by linarith
  have h := log_le_sub_one_of_pos (inv_pos.mpr g)
  rw [log_inv] at h
  apply h.trans
  rw [sub_le_iff_le_add,← one_div, div_le_iff₀ g]
  nlinarith

lemma first_cost {p : ℕ} {s K : ℝ} (hp : 3 ≤ p) (hs' : 4*s ≤ 1)
    (t : s * log p ≤ K) :
    -log (1 - exp (2*s*log p-log p)) ≤ 4*exp (2*K) * (1/p) := by
  have pp : (3:ℝ) ≤ p := by exact_mod_cast hp
  have pos : 0 < (p:ℝ) := by linarith
  have le : exp (2*s*log p-log p) ≤ 3/4 := by
    have e : exp (2*s*log p-log p)^2 ≤ 1/(p:ℝ) := by
      rw [sq,←exp_add,one_div,←exp_log pos,log_exp,←exp_neg,exp_le_exp]
      nlinarith [mul_le_mul_of_nonneg_right hs' (log_natCast_nonneg p)]
    have r : 1/(p:ℝ) ≤ 1/3 := one_div_le_one_div_of_le (by norm_num) pp
    nlinarith
  apply (log_discount (exp_pos _).le le).trans
  rw [exp_sub, exp_log pos,one_div]
  have a : exp (2*s*log p) ≤ exp (2*K) := exp_le_exp.mpr (by linarith)
  rw [div_eq_mul_inv,←mul_assoc]
  exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

lemma block_cost {p : ℕ} {b s K : ℝ} (hb : Budget b) (hp : 3 ≤ p)
    (hs : 0 < s) (hs' : 4*s ≤ 1) (t : s * log p ≤ K) :
    log (block b s p) ≤ 24 * exp (2*K) * (1/p) +
      6 * (- log (1 - exp (-(p-1:ℝ) * (2*s*decay b)))) := by
  let u := exp (2*s*log p-log p)
  let v := exp (-(p-1:ℝ) * (2*s*decay b))
  have a : 0 < 1-u := sub_pos.mpr ((le_max_left _ _).trans_lt
    (rate_lt hb hp (show 0 < 2*s by positivity) (by linarith)))
  have g : 1 < (p:ℝ) := by exact_mod_cast (show 1 < p by omega)
  have c : 0 < 1-v := sub_pos.mpr (exp_lt_one_iff.mpr
    (mul_neg_of_neg_of_pos (neg_neg_of_pos (sub_pos.mpr g))
      (mul_pos (by positivity) hb.decay_pos)))
  have z : exp (2*s*(log p-b*(p-1:ℝ))) ≤ v := by
    apply exp_le_exp.mpr
    unfold decay
    linarith [mul_le_mul_of_nonneg_left (log_gap hp b) hs.le]
  have r : (1-u)*(1-v) ≤ 1 - rate b (2*s) p := by
    have up : 0 < u := exp_pos _
    have vp : 0 < v := exp_pos _
    rw [le_sub_comm,rate,max_le_iff]
    change u ≤ _ ∧ _
    constructor
    · nlinarith
    · nlinarith
  have l := log_le_log (mul_pos a c) r
  rw [log_mul a.ne' c.ne'] at l
  rw [block,log_pow,log_inv]
  push_cast
  have e : -log (1-u) ≤ 4*exp (2*K) * (1/p) := first_cost hp hs' t
  change _ ≤ _ + 6 * -log (1-v)
  linarith

#print axioms block_cost
end
end Protected
