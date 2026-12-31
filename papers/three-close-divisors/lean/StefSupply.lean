import StefAttach
import Mathlib.Analysis.Complex.ExponentialBounds
namespace StefCount
open Real Finset

/-- A Chebyshev estimate is sufficient for the lower construction. -/
theorem supply {x : ℝ} (hx : 128 ≤ x) :
    x/2 ≤ ((Nat.primesLE ⌊x⌋₊).card : ℝ)*log x := by
  rw [Nat.primesLE_card_eq_primeCounting]
  have h : 1 < x := by linarith
  have lo := (div_le_iff₀ (log_pos h)).mp (Chebyshev.pi_ge' h)
  have aux := log_le_sub_one_of_pos (show 0 < (x+2)/8 by linarith)
  rw [Real.log_div (by linarith) (by norm_num)] at aux
  have h8 := log_le_sub_one_of_pos (show (0:ℝ)<8 by norm_num)
  nlinarith [mul_le_mul_of_nonneg_left log_two_gt_d9.le (show 0 ≤ x-1 by linarith)]

noncomputable def candidates (A : ℝ) (N m : ℕ) :=
  Nat.primesLE ⌊(N:ℝ)/m⌋₊ \ Ioc 0 ⌊A*m⌋₊

theorem enough {A : ℝ} {N m : ℕ} (ha : 1 < A) (hm : 0 < m)
    (big : 128 ≤ (N:ℝ)/m) (small : A*m * log N ≤ (N:ℝ)/m/4) :
    (N:ℝ)/m/4 ≤ (candidates A N m).card * log N := by
  let x := (N:ℝ)/m
  have ha0 : 0 < A := by linarith
  have h1 : x ≤ (N:ℝ) := div_le_self (by positivity) (by exact_mod_cast hm)
  have h2 : 0 < x := by unfold x; linarith
  have h3 : 0 ≤ log N := log_nonneg (by unfold x at h1; linarith)
  let primes := Nat.primesLE ⌊x⌋₊
  let discard := Ioc 0 ⌊A*m⌋₊
  have h4 : (primes.card:ℝ) ≤ (candidates A N m).card + A*m := by
    have h5 : (primes.card:ℝ) ≤ ((primes \ discard).card:ℝ) + discard.card := by
      exact_mod_cast (show primes.card ≤ (primes \ discard).card + discard.card by
        have hh := card_sdiff_add_card_inter primes discard
        have sub : (primes ∩ discard).card ≤ discard.card := card_le_card inter_subset_right
        omega)
    unfold discard at h5
    rw [Nat.card_Ioc, Nat.sub_zero] at h5
    exact h5.trans (add_le_add_right (Nat.floor_le (by positivity)) _)
  have h6 : x/2 ≤ ((candidates A N m).card + A*m)*log N :=
    (supply big).trans (mul_le_mul h4 (log_le_log h2 h1)
      (log_nonneg (by linarith)) (by positivity))
  unfold x at h6
  linarith

theorem produce {A : ℝ} {N : ℕ} (ha : 1 < A) (S : Finset ℕ)
    (base : ∀ m ∈ S, 0 < m ∧ Sparse A m)
    (big : ∀ m ∈ S, 128 ≤ (N:ℝ)/m)
    (small : ∀ m ∈ S, A*m * log N ≤ (N:ℝ)/m/4) :
    (N:ℝ)/4 * (∑ m ∈ S, (1:ℝ)/m) ≤ (exceptions A N).card * log N := by
  have count := lower N S (candidates A N) ha base (by
    intro m hm p hp
    obtain ⟨hp1,hp2⟩ := mem_sdiff.mp hp
    obtain ⟨hn,hprime⟩ := Nat.mem_primesLE.mp hp1
    have mp := (base m hm).1
    refine ⟨hprime,le_of_not_ge (fun h => hp2 (mem_Ioc.mpr ⟨hprime.pos,Nat.le_floor h⟩)),?_⟩
    have h := (Nat.le_floor_iff (by positivity)).mp hn
    exact_mod_cast (le_div_iff₀ (by positivity : 0 < (m:ℝ))).mp h)
  have hn : 0 ≤ log N := Real.log_natCast_nonneg _
  have c : (∑ m ∈ S, ((candidates A N m).card:ℝ)) ≤ (exceptions A N).card := by
    exact_mod_cast count
  apply le_trans _ (mul_le_mul_of_nonneg_right c hn)
  rw [mul_sum,sum_mul]
  apply sum_le_sum
  intro m hm
  rw [show (N:ℝ)/4*(1/m) = (N:ℝ)/m/4 by ring]
  exact enough ha (base m hm).1 (big m hm) (small m hm)
end StefCount
#print axioms StefCount.supply
#print axioms StefCount.enough
#print axioms StefCount.produce
