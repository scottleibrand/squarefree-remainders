import BoxMax
import Mathlib.Analysis.SpecificLimits.Normed

namespace Protected
open Real Finset
noncomputable section

/-- Overlap bound in a previously visited coordinate. -/
def prior (p : ℕ) (A : Axis) (i j : ℕ) :=
  if max i j = 0 then 1 else 2 * mass p A (max i j)

def pair (b s : ℝ) (p : ℕ) (A : Axis) (i j : ℕ) :=
  factor s p i * factor s p j * prior p A i j * offset b s p A ^ 2

def single (b s : ℝ) (p : ℕ) (A : Axis) (i : ℕ) :=
  factor s p i * mass p A i * offset b s p A

lemma prior_pos (p : ℕ) (A : Axis) (i j : ℕ) : 0 ≤ prior p A i j := by
  have := mass_pos p A (max i j)
  unfold prior
  split <;> positivity

lemma pair_pos (b s : ℝ) (p : ℕ) (A : Axis) (i j : ℕ) :
    0 ≤ pair b s p A i j := by
  have := prior_pos p A i j
  have := factor_pos s p i
  have := factor_pos s p j
  unfold pair
  positivity

lemma single_pos (b s : ℝ) (p : ℕ) (A : Axis) (i : ℕ) :
    0 ≤ single b s p A i :=
  mul_nonneg (mul_nonneg (factor_pos ..).le (mass_pos ..)) (offset_pos ..).le

lemma factor_mono {s : ℝ} (hs : 0 < s) (p : ℕ) : Monotone (factor s p) :=
  fun _ _ h => pow_le_pow_right₀ (one_le_exp_iff.mpr
    (mul_nonneg hs.le (log_natCast_nonneg _))) h

lemma odd_pair {p : ℕ} {A : Axis} (hp : 3 ≤ p) (ha : Legal A p)
    {b s : ℝ} (hb : Budget b) (hs : 0 < s) (i j : ℕ) :
    pair b s p A i j ≤ shellBound (rate b (2*s) p) (max i j) := by
  have g : price b p = b := ite_eq_right (by omega : p ≠ 2)
  unfold pair prior shellBound
  split
  next h =>
    have e := offset_le hb hs p A
    have a := offset_pos b s p A
    rw [show i = 0 by omega, show j = 0 by omega,factor_zero,mul_one,mul_one]
    nlinarith
  have z := prefix_cap (show 1 < p by omega) ha hb (show 0 < 2*s by positivity) (max i j)
  rw [g,factor_two,offset_two] at z
  have w : factor s p i * factor s p j ≤ factor s p (max i j)^2 := by
    rw [sq]
    exact mul_le_mul (factor_mono hs p (le_max_left _ _)) (factor_mono hs p (le_max_right _ _))
      (factor_pos ..).le (factor_pos ..).le
  have up := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right w
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (mass_pos p A (max i j)))) (sq_nonneg (offset b s p A))
  linarith only [up,z]

theorem odd_total {p : ℕ} {A : Axis} (hp : 3 ≤ p) (ha : Legal A p)
    {b s : ℝ} (hb : Budget b) (hs : 0 < s) (hs' : 2*s < 1) (n : ℕ) :
    (∑ i ∈ range n, ∑ j ∈ range n, pair b s p A i j) ≤
      (1-rate b (2*s) p)⁻¹^6 :=
  (sum_le_sum (fun i _ => sum_le_sum (fun j _ => odd_pair hp ha hb hs i j))).trans
    (mass_shell (rate_pos ..) (rate_lt hb hp (by positivity) hs') n)

lemma geom_pos {r : ℝ} (hr : 0 ≤ r) (lt : r < 1) (n : ℕ) :
    (∑ i ∈ range n, r^(i+1)) ≤ r*(1-r)⁻¹ := by
  simp_rw [pow_succ', ←mul_sum]
  apply mul_le_mul_of_nonneg_left _ hr
  have h := hasSum_geometric_of_lt_one hr lt
  rw [← h.tsum_eq]
  exact h.summable.sum_le_tsum _ (fun _ _ => by positivity)

theorem new_total {p : ℕ} {A : Axis} (hp : 3 ≤ p) (ha : Legal A p)
    {b s : ℝ} (hb : Budget b) (hs : 0 < s) (hs' : s < 1) (n : ℕ) :
    (∑ i ∈ range n, single b s p A (i+1)) ≤
      rate b s p * (1-rate b s p)⁻¹ := by
  refine le_trans (sum_le_sum fun i _ => ?_) (geom_pos (rate_pos ..).le (rate_lt hb hp hs hs') n)
  have g : price b p = b := ite_eq_right (by omega : p ≠ 2)
  simpa only [g,single] using prefix_cap (show 1 < p by omega) ha hb hs (i+1)

#print axioms odd_total
#print axioms new_total
end
end Protected
