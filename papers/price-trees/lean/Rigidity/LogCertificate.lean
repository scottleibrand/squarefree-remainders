import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Integer logarithm bounds of paper/check_depth5.py including rounding. -/
namespace Rigidity
open Finset Real

def atanhFloor (x y i : ℕ) : ℕ :=
  2 * 10^16 * x^(2*i+1) / ((2*i+1)*y^(2*i+1))

def atanhLow (x y : ℕ) := ∑ i ∈ range 20, atanhFloor x y i

private theorem one_floor {u v : ℕ} (hv : 0 < v) :
    ((u/v : ℕ) : ℝ) ≤ (u:ℝ)/v ∧ (u:ℝ)/v ≤ ((u/v : ℕ) : ℝ) + 1 := by
  refine ⟨Nat.cast_div_le,?_⟩
  rw [div_le_iff₀ (by positivity : (0:ℝ) < v)]
  exact_mod_cast ((Nat.div_lt_iff_lt_mul hv).mp (Nat.lt_succ_self (u/v))).le

theorem atanh_bounds {x y : ℕ} (hy : 0 < y) (h : 3*x ≤ y) :
    let t := (x:ℝ)/y
    (atanhLow x y : ℝ) ≤ 10^16 * log ((1+t)/(1-t)) ∧
      10^16 * log ((1+t)/(1-t)) ≤ (atanhLow x y : ℝ) + 21 := by
  let t := (x:ℝ)/y
  have ht : 0 ≤ t := by unfold t; positivity
  have hu : t ≤ 1/3 := by
    unfold t
    rw [div_le_iff₀ (by positivity : (0:ℝ) < y)]
    linarith [show 3*(x:ℝ) ≤ y by exact_mod_cast h]
  have ht1 : t < 1 := by linarith
  let f := fun i : ℕ => t^(2*i+1) / (2*(i:ℝ)+1)
  have pair (i : ℕ) :
      (atanhFloor x y i : ℝ) ≤ (2*10^16) * f i ∧
        (2*10^16) * f i ≤ (atanhFloor x y i : ℝ) + 1 := by
    have hf := one_floor (u := 2 * 10^16 * x^(2*i+1))
      (show 0 < (2*i+1)*y^(2*i+1) by positivity)
    unfold atanhFloor
    have he : (↑(2 * 10^16 * x^(2*i+1) : ℕ) : ℝ) / ↑((2*i+1)*y^(2*i+1) : ℕ) =
        (2*10^16) * f i := by
      unfold f t
      push_cast
      rw [div_pow]
      field_simp
      ring
    rwa [he] at hf
  have h0 := sum_le_sum (s := range 20) (fun i _ => (pair i).1)
  have h1 := sum_le_sum (s := range 20) (fun i _ => (pair i).2)
  rw [← mul_sum,← Nat.cast_sum] at h0
  rw [← mul_sum,sum_add_distrib,← Nat.cast_sum] at h1
  simp only [sum_const,card_range,nsmul_eq_mul,mul_one,Nat.cast_ofNat] at h1
  have hl := sum_range_le_log_div ht ht1 20
  have hr := sum_range_sub_log_div_le (show |t| < 1 by rwa [abs_of_nonneg ht]) 20
  rw [abs_of_nonneg ht] at hr
  have herr : t^(2*20+1) / (1-t^2) ≤ 1 / (2 * 10^16 : ℝ) := by
    have hs := pow_le_pow_left₀ ht hu 2
    rw [div_le_iff₀ (by linarith : 0 < 1-t^2)]
    linarith [pow_le_pow_left₀ ht hu (2*20+1)]
  change (atanhLow x y : ℝ) ≤ 10^16 * log ((1+t)/(1-t)) ∧
      10^16 * log ((1+t)/(1-t)) ≤ (atanhLow x y : ℝ) + 21
  unfold atanhLow
  unfold f at h0 h1
  exact ⟨by linarith, by linarith [(abs_le.mp (hr.trans herr)).2]⟩

def scaledLogLo (n k : ℕ) : ℕ := k * atanhLow 1 3 + atanhLow (n - 2^k) (n + 2^k)
def scaledLogHi (n k : ℕ) : ℕ := scaledLogLo n k + (k+1)*21

theorem integer_log_bounds {n k : ℕ} (hl : 2^k ≤ n) (hu : n < 2^(k+1)) :
    (scaledLogLo n k : ℝ) ≤ 10^16 * log n ∧ 10^16 * log n ≤ (scaledLogHi n k : ℝ) := by
  rw [pow_succ] at hu
  have hp : 0 < n := lt_of_lt_of_le (by positivity) hl
  have hn := atanh_bounds (show 0 < n+2^k by positivity)
    (show 3*(n-2^k) ≤ n+2^k by omega)
  have hd := atanh_bounds (x := 1) (y := 3) (by decide) (by decide)
  dsimp only at hd hn
  rw [show (1+(↑(1:ℕ):ℝ)/↑(3:ℕ))/(1-(↑(1:ℕ):ℝ)/↑(3:ℕ)) = 2 by norm_num] at hd
  rw [Nat.cast_sub hl,Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat] at hn
  have he : (1 + ((n:ℝ)-2^k)/(n+2^k))/(1 - ((n:ℝ)-2^k)/(n+2^k)) = n/2^k := by
    have hh : 0 < (n:ℝ) + 2^k := by positivity
    rw [← div_self hh.ne']
    field_simp
    ring
  rw [he,log_div (by positivity) (by positivity),log_pow] at hn
  unfold scaledLogHi scaledLogLo
  push_cast
  constructor
  · linarith [hn.1, mul_le_mul_of_nonneg_left hd.1 (Nat.cast_nonneg (α := ℝ) k)]
  · linarith [hn.2, mul_le_mul_of_nonneg_left hd.2 (Nat.cast_nonneg (α := ℝ) k)]

/-- The expression used by entropy_lower for a row with weights
p/N, (N-p)/(2N), (N-p)/(2N). The log bounds may be reused across rows. -/
theorem entropy_lower {p N : ℕ} (hp : 0 < p) (hn : p < N)
    {a b c d : ℝ} (ha : a ≤ 10^16 * log N) (hb : 10^16 * log p ≤ b)
    (hc : c ≤ 10^16 * log (↑(2*N : ℕ))) (hd : 10^16 * log (↑(N-p : ℕ)) ≤ d) :
    let P := (p:ℝ)/N
    ((p:ℝ) * (a-b) + ((N:ℝ)-p) * (c-d)) / (10^16*N) ≤
       -P * log P - (1-P) * log ((1-P)/2) := by
  have hN : (0:ℝ) < N := by exact_mod_cast hp.trans hn
  have hp' : (0:ℝ) < p := by exact_mod_cast hp
  have hm : (0:ℝ) < (N:ℝ)-p := sub_pos.mpr (by exact_mod_cast hn)
  rw [Nat.cast_sub hn.le] at hd
  push_cast at hc
  dsimp only
  rw [show (1:ℝ)-(p:ℝ)/N = (N-p : ℝ)/N by field_simp,
    div_right_comm, log_div hp'.ne' hN.ne']
  have htmp : ((N:ℝ)-p)/2/N = ((N:ℝ)-p)/(2*N) := by field_simp
  rw [htmp, log_div hm.ne' (by positivity)]
  rw [div_le_iff₀ (by positivity)]
  have h1 := mul_le_mul_of_nonneg_left (sub_le_sub ha hb) hp'.le
  have h2 := mul_le_mul_of_nonneg_left (sub_le_sub hc hd) hm.le
  convert add_le_add h1 h2 using 1
  field_simp
  ring

end Rigidity
