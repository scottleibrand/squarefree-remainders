import PairLiftsBad
import PairLiftsCount

/-! Averaging prime-square roots across a dyadic interval. An
external integer witness N must be nonzero and control every
repeated reduction. No uniform simple-root hypothesis is required. -/
namespace PairLifts
open Finset Polynomial

theorem average {F : ℤ[X]} {V C N : ℕ} (deg : F.natDegree ≤ 6)
    (vp : 2 ≤ V) (np : 0 < N) (size : N ≤ (2*V)^C)
    (nz : ∀ v ∈ primes V, F.map (Int.castRingHom (ZMod v)) ≠ 0)
    (exc : ∀ v ∈ primes V, ∀ a ∈ roots F v, (v:ℤ) ∣ F.derivative.eval (a:ℤ) → v ∣ N) :
    (∑ v ∈ primes V, (roots F v).card) ≤ (6+24*C)*V := by
  calc
    _ ≤ ∑ v ∈ primes V, (6 + if v ∣ N then 12*V else 0) := by
      apply sum_le_sum
      intro v hv
      have ⟨⟨_,le⟩,pr⟩ := prime_mem.mp hv
      by_cases dn : v ∣ N
      · rw [ite_eq_left dn]
        have := all deg pr (nz v hv)
        omega
      · rw [ite_eq_right dn,add_zero]
        have h := simple deg pr (nz v hv)
        have he : (roots F v).filter (fun a : ℕ => ¬(v:ℤ) ∣ F.derivative.eval (a:ℤ)) =
            roots F v := filter_true_of_mem fun a ha e => dn (exc v hv a ha e)
        rwa [he] at h
    _ = (primes V).card*6+((primes V).filter (fun v => v ∣ N)).card*(12*V) := by
      rw [sum_add_distrib,← sum_filter,sum_const,sum_const]
      simp only [smul_eq_mul]
    _ ≤ V*6+2*C*(12*V) := Nat.add_le_add (Nat.mul_le_mul_right _ (prime_size V))
        (Nat.mul_le_mul_right _ (exceptional vp np size))
    _ = (6+24*C)*V := by ring

#print axioms average
end PairLifts
