import PrimeWindow
import Mathlib.NumberTheory.Chebyshev

/-! Explicit prime-input consequences. No PNT is needed for the statement
relative to all primes. For a specified progression we expose a denominator
hypothesis, so that use of the classical PNT in progressions is visible. -/
namespace ShiftGap.Window
open Finset Real Filter
noncomputable section
open scoped Classical
set_option exponentiation.threshold 5000

def large (X : ℕ) : Prop := 4160*376 ≤ Nat.log 2 X

theorem big {X : ℕ} (h : large X) : 128 ≤ X :=
  (le_trans (by decide : 128 ≤ 4160*376) h).trans (Nat.log_le_self 2 X)

theorem choose_bound {X : ℕ} (h : large X) :
    ∃ B : ℕ, 1 < B ∧ (10^520)^2 ≤ B ∧ B^376 ≤ X ∧ X ≤ B^800 := by
  let k := Nat.log 2 X / 376
  have hk : 4160 ≤ k := (Nat.le_div_iff_mul_le (by decide)).mpr h
  have xp := big h
  have small : (10^520)^2 ≤ (2:ℕ)^k := by
    calc
      _ ≤ ((2^4)^520)^2 := Nat.pow_le_pow_left (Nat.pow_le_pow_left (by decide) _) _
      _ ≤ _ := by rw [← pow_mul,← pow_mul];exact Nat.pow_le_pow_right (by decide) hk
  refine ⟨2^k,one_lt_pow₀ (by decide) (by omega),small,?_,?_⟩
  · rw [← pow_mul]
    exact (Nat.pow_le_pow_right (by decide) (Nat.div_mul_le_self ..)).trans
      (Nat.pow_log_le_self 2 (by omega : X ≠ 0))
  · rw [← pow_mul]
    have l := Nat.lt_pow_succ_log_self (by decide : 1 < (2:ℕ)) X
    have up : Nat.log 2 X < k*376+376 := Nat.lt_div_mul_add (by decide)
    exact l.le.trans (Nat.pow_le_pow_right (by decide) (by omega))

theorem log_root {x : ℝ} (hx : 0 ≤ x) : log x ≤ 2*√x := by
  have h := log_le_self (sqrt_nonneg x)
  rw [log_sqrt hx] at h
  linarith

theorem constant_estimate {B X : ℕ} (hb : 1 < B) (hx : 1 < X)
    (low : (10^520)^2 ≤ B) (high : X ≤ B^800) :
    (746 / (10^514 * log (B:ℝ)) + 258/(B:ℝ)) * log X ≤ 1/10^508 := by
  have p : 1 < (B:ℝ) := by exact_mod_cast hb
  have b0 : 0 < (B:ℝ) := by linarith
  have lp := log_pos p
  have xp : 1 < (X:ℝ) := by exact_mod_cast hx
  have big : (10:ℝ)^520 ≤ √(B:ℝ) :=
    (le_sqrt (by positivity) (by positivity)).mpr (by exact_mod_cast low)
  have small : log (X:ℝ) ≤ 800*log (B:ℝ) := by
    apply le_trans (log_le_log (by positivity : 0 < (X:ℝ))
      (by exact_mod_cast high : (X:ℝ) ≤ (B:ℝ)^800))
    rw [log_pow];push_cast;exact le_rfl
  have part : (258:ℝ)/B*(800*log B) ≤ 412800/10^520 := by
    calc
      _ ≤ (258:ℝ)/B*(800*(2*√(B:ℝ))) := by gcongr;exact log_root b0.le
      _ = 412800/√(B:ℝ) := by
        field_simp
        nlinarith [sq_sqrt b0.le]
      _ ≤ _ := by gcongr
  apply le_trans (mul_le_mul_of_nonneg_left small (by positivity))
  rw [add_mul]
  have eq : 746 / (10^514 * log (B:ℝ)) * (800*log B) = 596800/10^514 := by
    rw [div_mul_eq_mul_div,mul_left_comm,← mul_assoc,mul_div_mul_right _ _ lp.ne']
    norm_num
  rw [eq]
  exact (add_le_add le_rfl part).trans (by norm_num)

theorem prime_normalized {A : Finset ℕ} {X : ℕ} (h : large X)
    (hx : ∀ n ∈ A, n ≤ X) (prime : ∀ n ∈ A, n.Prime) (bad : ∀ n ∈ A, Fails n) :
    (A.card:ℝ)*log X ≤ X/(10:ℝ)^508 := by
  obtain ⟨B,hb,low,size,high⟩ := choose_bound h
  have hX : 1 < X := lt_of_lt_of_le (by decide) (big h)
  apply le_trans (mul_le_mul_of_nonneg_right (prime_count hb hx prime bad size) (log_natCast_nonneg X))
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left (constant_estimate hb hX low high)
    (Nat.cast_nonneg (α:=ℝ) X)).trans_eq (mul_one_div ..)

theorem cheb {X : ℕ} (h : 128 ≤ X) :
    (X:ℝ) ≤ 4 * X.primeCounting * log X := by
  have x : 128 ≤ (X:ℝ) := by exact_mod_cast h
  have xp : 1 < (X:ℝ) := by linarith
  have largeLog := (div_le_iff₀ (log_pos xp)).mp (Chebyshev.pi_ge X)
  have small : log ((X:ℝ)+1) ≤ (X:ℝ)/4 := by
    apply (log_root (by positivity)).trans
    have rt : √((X:ℝ)+1) ≤ (X:ℝ)/8 := by
      rw [sqrt_le_iff]
      exact ⟨by positivity,by nlinarith⟩
    linarith
  nlinarith [mul_le_mul_of_nonneg_left log_two_gt_d9.le (Nat.cast_nonneg (α:=ℝ) X)]

/-- Counts among all primes. There is no assumption about prime distribution
beyond the elementary Chebyshev bound already in mathlib. -/
theorem among_primes {A : Finset ℕ} {X : ℕ} (h : large X)
    (hx : ∀ n ∈ A, n ≤ X) (prime : ∀ n ∈ A, n.Prime) (bad : ∀ n ∈ A, Fails n) :
    (A.card:ℝ) ≤ 4 * X.primeCounting / (10:ℝ)^508 := by
  have xp : 1 < (X:ℝ) := by exact_mod_cast (lt_of_lt_of_le (by decide : 1 < 128) (big h))
  apply le_of_mul_le_mul_right _ (log_pos xp)
  rw [div_mul_eq_mul_div]
  exact (prime_normalized h hx prime bad).trans (div_le_div_of_nonneg_right (cheb (big h))
    (by positivity))

def progression (c X : ℕ) :=
  (Ioc 0 X).filter (fun n => n.Prime ∧ n ≡ c [MOD 36])

def prime_bad (c X : ℕ) := (progression c X).filter Fails

theorem among_progression (c : ℕ) {X : ℕ} (h : large X)
    (available : (X:ℝ) ≤ 13*(progression c X).card * log X) :
    ((prime_bad c X).card:ℝ) ≤ 13*(progression c X).card/(10:ℝ)^508 := by
  have xp : 1 < (X:ℝ) := by exact_mod_cast (lt_of_lt_of_le (by decide : 1 < 128) (big h))
  apply le_of_mul_le_mul_right _ (log_pos xp)
  rw [div_mul_eq_mul_div]
  apply le_trans _ (div_le_div_of_nonneg_right available (by positivity))
  apply prime_normalized h
  · exact fun _ hn => (mem_Ioc.mp (mem_filter.mp (mem_filter.mp hn).1).1).2
  · exact fun _ hn => (mem_filter.mp (mem_filter.mp hn).1).2.1
  exact fun _ hn => (mem_filter.mp hn).2

private theorem eventual_pow (k : ℕ) : ∀ᶠ X : ℕ in atTop, k ≤ Nat.log 2 X := by
  filter_upwards [eventually_ge_atTop ((2:ℕ)^k)] with X hX
  exact Nat.le_log_of_pow_le (by decide) hX

/-- All sufficiently large cutoffs meet the explicit size test. -/
theorem eventually_large : ∀ᶠ X : ℕ in atTop, large X := by
  exact eventual_pow _

/-- The only analytic hypothesis required for a fixed reduced progression
is the usual PNT for that progression. No uniform version is needed. -/
theorem from_progression_PNT (c : ℕ)
    (pnt : Tendsto (fun X : ℕ => (progression c X).card * log X / (X:ℝ)) atTop
      (nhds (1/12:ℝ))) :
    ∀ᶠ X : ℕ in atTop,
    ((prime_bad c X).card:ℝ) ≤ 13*(progression c X).card/(10:ℝ)^508 := by
  have denom := pnt.eventually (lt_mem_nhds (by norm_num : (1:ℝ)/13 < 1/12))
  filter_upwards [eventually_large,denom] with X h hx
  apply among_progression c h
  have xp : 0 < (X:ℝ) := by exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 128) (big h))
  have lb : (1:ℝ)/13 < (progression c X).card * log X / (X:ℝ) := hx
  rw [lt_div_iff₀ xp] at lb
  linarith

end
end ShiftGap.Window
