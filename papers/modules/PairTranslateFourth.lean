import PairTranslateSlice
import PairTranslateCount

/-! Sum over the smaller prime before estimating the exceptional
lifts. The same auxiliary set, of cardinality Q, is used for every
smaller prime. All constants are absolute. -/
namespace PairEnergy
open Finset
open scoped Classical
noncomputable section
open PairLifts (primes)
variable {Q V Z H X U q v a : ℕ} {n : Quad} {t : ℤ} {L : Finset ℕ} {S : Finset (ℕ × ℕ)}

lemma sum_fourth {A B : ℕ} (law : averaged) (vp : 4 ≤ V) (short : 2*Z ≤ V)
    (r : ℕ → ℕ) (per : ∀ v ∈ primes V,
      Q*Z*(r v)^4 ≤ A+B*translations (v^2) Z) :
    Q*Z*(∑ v ∈ primes V, r v)^4 ≤ V^3*(V*A+B*(73056*V*Z^4)) := by
  have len := PairLifts.prime_size V
  have h := sum_le_sum (s:=primes V) per
  rw [← mul_sum,sum_add_distrib,sum_const,smul_eq_mul,← mul_sum] at h
  calc
    _ ≤ Q*Z*(V^3 * ∑ v ∈ primes V, (r v)^4) :=
      Nat.mul_le_mul_left _ ((fourth_sum (primes V) r).trans
        (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left len _)))
    _ = V^3*(Q*Z*∑ v ∈ primes V, (r v)^4) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (h.trans
      (Nat.add_le_add (Nat.mul_le_mul_right _ len) (Nat.mul_le_mul_left _ (law vp short))))

lemma budget {N : ℕ} (qp : 0 < Q) (zp : 0 < Z) (cap : H*Q^2 ≤ Z^3)
    (cnt : Q*(4*Z)*N^4 ≤ V^3*(V*(16384*Q*(4*Z)*H^2*Q^4)+
      32*H*Q^3*(73056*V*(4*Z)^4))) :
    N^4 ≤ 128^4*V^4*Z^6 := by
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < Q*(4*Z))
  apply cnt.trans
  calc
    _ = Q*(4*Z)*V^4*(16384*(H*Q^2)^2+32*73056*64*(H*Q^2)*Z^3) := by ring
    _ ≤ Q*(4*Z)*V^4*(16384*(Z^3)^2+32*73056*64*Z^3*Z^3) := by gcongr
    _ = Q*(4*Z)*((16384+32*73056*64)*V^4*Z^6) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_right _ (by decide : 16384+32*73056*64 ≤ 128^4)))

#print axioms budget
end
end PairEnergy
