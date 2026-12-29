import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Higher precision variant of LogCertificate for the sharp separation ratio. -/
namespace Rigidity
open Finset Real

def preciseFloor (x y i : ℕ) : ℕ :=
  2 * 10^23 * x^(2*i+1) / ((2*i+1)*y^(2*i+1))

def preciseLow (x y : ℕ) := ∑ i ∈ range 27, preciseFloor x y i

private theorem one_floor {u v : ℕ} (hv : 0 < v) :
    ((u/v : ℕ) : ℝ) ≤ (u:ℝ)/v ∧ (u:ℝ)/v ≤ ((u/v : ℕ) : ℝ) + 1 := by
  refine ⟨Nat.cast_div_le,?_⟩
  rw [div_le_iff₀ (by positivity : (0:ℝ) < v)]
  exact_mod_cast ((Nat.div_lt_iff_lt_mul hv).mp (Nat.lt_succ_self (u/v))).le

theorem precise_bounds {x y : ℕ} (hy : 0 < y) (h : 3*x ≤ y) :
    let t := (x:ℝ)/y
    (preciseLow x y : ℝ) ≤ 10^23 * log ((1+t)/(1-t)) ∧
      10^23 * log ((1+t)/(1-t)) ≤ (preciseLow x y : ℝ) + 28 := by
  let t := (x:ℝ)/y
  have ht : 0 ≤ t := by unfold t; positivity
  have hu : t ≤ 1/3 := by
    unfold t
    rw [div_le_iff₀ (by positivity : (0:ℝ) < y)]
    linarith [show 3*(x:ℝ) ≤ y by exact_mod_cast h]
  have ht1 : t < 1 := by linarith
  let f := fun i : ℕ => t^(2*i+1) / (2*(i:ℝ)+1)
  have pair (i : ℕ) :
      (preciseFloor x y i : ℝ) ≤ (2*10^23) * f i ∧
        (2*10^23) * f i ≤ (preciseFloor x y i : ℝ) + 1 := by
    have hf := one_floor (u := 2 * 10^23 * x^(2*i+1))
      (show 0 < (2*i+1)*y^(2*i+1) by positivity)
    unfold preciseFloor
    have he : (↑(2 * 10^23 * x^(2*i+1) : ℕ) : ℝ) / ↑((2*i+1)*y^(2*i+1) : ℕ) =
        (2*10^23) * f i := by
      unfold f t
      push_cast
      rw [div_pow]
      field_simp
      ring
    rwa [he] at hf
  have h0 := sum_le_sum (s := range 27) (fun i _ => (pair i).1)
  have h1 := sum_le_sum (s := range 27) (fun i _ => (pair i).2)
  rw [← mul_sum,← Nat.cast_sum] at h0
  rw [← mul_sum,sum_add_distrib,← Nat.cast_sum] at h1
  simp only [sum_const,card_range,nsmul_eq_mul,mul_one,Nat.cast_ofNat] at h1
  have hl := sum_range_le_log_div ht ht1 27
  have hr := sum_range_sub_log_div_le (show |t| < 1 by rwa [abs_of_nonneg ht]) 27
  rw [abs_of_nonneg ht] at hr
  have herr : t^(2*27+1) / (1-t^2) ≤ 1 / (2 * 10^23 : ℝ) := by
    have hs := pow_le_pow_left₀ ht hu 2
    rw [div_le_iff₀ (by linarith : 0 < 1-t^2)]
    linarith [pow_le_pow_left₀ ht hu (2*27+1)]
  change (preciseLow x y : ℝ) ≤ 10^23 * log ((1+t)/(1-t)) ∧
      10^23 * log ((1+t)/(1-t)) ≤ (preciseLow x y : ℝ) + 28
  unfold preciseLow
  unfold f at h0 h1
  exact ⟨by linarith, by linarith [(abs_le.mp (hr.trans herr)).2]⟩

set_option maxHeartbeats 1200000

theorem precise_two :
    69314718055994530941713 ≤ 10^23 * log (2/1) ∧
    10^23 * log (2/1) ≤ 69314718055994530941741 := by
  have h := precise_bounds (x := 1) (y := 3) (by decide) (by decide)
  dsimp only at h
  rw [show preciseLow 1 3 = 69314718055994530941713 by decide +kernel] at h
  norm_num at h ⊢
  exact h

theorem precise_half :
    40546510810816438197796 ≤ 10^23 * log (3/2) ∧
    10^23 * log (3/2) ≤ 40546510810816438197824 := by
  have h := precise_bounds (x := 1) (y := 5) (by decide) (by decide)
  dsimp only at h
  rw [show preciseLow 1 5 = 40546510810816438197796 by decide +kernel] at h
  norm_num at h ⊢
  exact h

theorem precise_sixth :
    15415067982725830429283 ≤ 10^23 * log (7/6) ∧
    10^23 * log (7/6) ≤ 15415067982725830429311 := by
  have h := precise_bounds (x := 1) (y := 13) (by decide) (by decide)
  dsimp only at h
  rw [show preciseLow 1 13 = 15415067982725830429283 by decide +kernel] at h
  norm_num at h ⊢
  exact h

theorem precise_eLo :
    30685281944005469056054 ≤ 10^23 * log (27182818284590452353/20000000000000000000) ∧
    10^23 * log (27182818284590452353/20000000000000000000) ≤ 30685281944005469056082 := by
  have h := precise_bounds (x := 7182818284590452353) (y := 47182818284590452353) (by decide) (by decide)
  dsimp only at h
  rw [show preciseLow 7182818284590452353 47182818284590452353 = 30685281944005469056054 by decide +kernel] at h
  norm_num at h ⊢
  exact h

theorem precise_eHi :
    30685281944005469059732 ≤ 10^23 * log (13591409142295226177/10000000000000000000) ∧
    10^23 * log (13591409142295226177/10000000000000000000) ≤ 30685281944005469059760 := by
  have h := precise_bounds (x := 3591409142295226177) (y := 23591409142295226177) (by decide) (by decide)
  dsimp only at h
  rw [show preciseLow 3591409142295226177 23591409142295226177 = 30685281944005469059732 by decide +kernel] at h
  norm_num at h ⊢
  exact h

theorem precise_qLo :
    15182232594702720041572 ≤ 10^23 * log (10000000000000000000/8591409142295226177) ∧
    10^23 * log (10000000000000000000/8591409142295226177) ≤ 15182232594702720041600 := by
  have h := precise_bounds (x := 1408590857704773823) (y := 18591409142295226177) (by decide) (by decide)
  dsimp only at h
  rw [show preciseLow 1408590857704773823 18591409142295226177 = 15182232594702720041572 by decide +kernel] at h
  norm_num at h ⊢
  exact h

theorem precise_qHi :
    15182232594702720047392 ≤ 10^23 * log (20000000000000000000/17182818284590452353) ∧
    10^23 * log (20000000000000000000/17182818284590452353) ≤ 15182232594702720047420 := by
  have h := precise_bounds (x := 2817181715409547647) (y := 37182818284590452353) (by decide) (by decide)
  dsimp only at h
  rw [show preciseLow 2817181715409547647 37182818284590452353 = 15182232594702720047392 by decide +kernel] at h
  norm_num at h ⊢
  exact h

end Rigidity
