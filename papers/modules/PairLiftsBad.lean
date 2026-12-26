import PairLiftsStatement
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-! An integer witness of polynomial size in the prime scale has
only a bounded number of exceptional prime factors in this interval. -/
namespace PairLifts
open Finset

theorem prime_mem {v V : ℕ} : v ∈ primes V ↔ (V < v ∧ v ≤ 2*V) ∧ v.Prime := by
  simp only [primes,mem_filter,mem_Ioc]

theorem prime_size (V : ℕ) : (primes V).card ≤ V := by
  unfold primes
  apply le_trans (card_filter_le _ _)
  rw [Nat.card_Ioc]
  omega

theorem exceptional {V C N : ℕ} (vp : 2 ≤ V) (np : 0 < N) (size : N ≤ (2*V)^C) :
    ((primes V).filter (fun v => v ∣ N)).card ≤ 2*C := by
  let E := (primes V).filter (fun v => v ∣ N)
  have sub : E ⊆ N.primeFactors := by
    intro v hv
    obtain ⟨h,d⟩ := mem_filter.mp hv
    exact Nat.mem_primeFactors.mpr ⟨(prime_mem.mp h).2,d,np.ne'⟩
  have dv : ∏ v ∈ E, v ∣ N :=
    dvd_trans (prod_dvd_prod_of_subset E N.primeFactors id sub) (Nat.prod_primeFactors_dvd N)
  apply (Nat.pow_le_pow_iff_right (show 1 < V by omega)).mp
  calc
    V^E.card = ∏ _v ∈ E, V := by rw [prod_const]
    _ ≤ ∏ v ∈ E, v := prod_le_prod fun v hv => (prime_mem.mp (mem_filter.mp hv).1).1.1.le
    _ ≤ N := Nat.le_of_dvd np dv
    _ ≤ (2*V)^C := size
    _ ≤ (V^2)^C := Nat.pow_le_pow_left (by rw [sq]; exact Nat.mul_le_mul_right _ vp) _
    _ = V^(2*C) := (pow_mul V 2 C).symm

end PairLifts
