import AtomGraphModel

namespace LocalLaw
open Finset Filter Real Spread ShiftGap Representation
open scoped Classical Topology
noncomputable section
variable {B D N M W T X p q k r a b i n : ℕ} {z v ε δ η τ C : ℝ} {S J U V : Finset ℕ}
  {f g h : ℕ → ℝ} {A : ℕ → Finset ℕ}

/-! Build each incompatibility edge by taking the union of
the unequal-digit tests for all shared prime-power levels. -/

def digit (p j x : ℕ) := (x / p^j) % p

lemma power_digits (p k a b : ℕ) :
    a ≡ b [MOD p^k] ↔ ∀ j < k, digit p j a = digit p j b := by
  constructor
  · intro h j l
    have eq : a % (p^j*p) = b % (p^j*p) :=
      Nat.ModEq.of_dvd (by rw [← pow_succ];exact pow_dvd_pow p l) h
    unfold digit
    rw [← Nat.mod_mul_right_div_self,← Nat.mod_mul_right_div_self b,eq]
  intro h
  induction k with
  | zero => rw [pow_zero];exact Nat.modEq_one
  | succ k ih =>
    have aux : a % (p^k) = b % (p^k) := ih (fun i l => h i (by omega))
    rw [pow_succ]
    unfold Nat.ModEq
    rw [Nat.mod_mul,Nat.mod_mul (x:=b),aux]
    exact congrArg (fun y => b % p^k + p^k * y) (h k (by omega))

lemma all_powers (m a b : ℕ) :
    a ≡ b [MOD m] ↔ ∀ p k : ℕ, p.Prime → p^k ∣ m → a ≡ b [MOD p^k] := by
  refine ⟨fun eq _ _ _ h => eq.of_dvd h,?_⟩
  intro h
  rcases le_total a b with l|l
  · rw [Nat.modEq_iff_dvd' l,Nat.dvd_iff_prime_pow_dvd_dvd]
    exact fun p k hp hd => (Nat.modEq_iff_dvd' l).mp (h _ _ hp hd)
  rw [Nat.ModEq.comm,Nat.modEq_iff_dvd' l,Nat.dvd_iff_prime_pow_dvd_dvd]
  exact fun p k hp hd => (Nat.modEq_iff_dvd' l).mp (h _ _ hp hd).symm

theorem same_digits (m n a b : ℕ) :
    a ≡ b [MOD Nat.gcd m n] ↔
      ∀ p j : ℕ, p.Prime → p^(j+1) ∣ m → p^(j+1) ∣ n → digit p j a = digit p j b := by
  rw [all_powers]
  constructor
  · intro h p j hp m n
    exact (power_digits ..).mp (h _ _ hp (Nat.dvd_gcd m n)) j (by omega)
  intro h p k hp div
  rw [power_digits]
  intro j l
  have dj := (pow_dvd_pow p (show j+1 ≤ k by omega)).trans div
  exact h p j hp (dj.trans (Nat.gcd_dvd_left ..)) (dj.trans (Nat.gcd_dvd_right ..))

end
end LocalLaw
