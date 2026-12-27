import BoxLadder
import Mathlib.FieldTheory.Finite.Basic

namespace Protected
open Finset
noncomputable section

/-- One arithmetic progression of exponents works for an entire list of multipliers. -/
lemma simultaneous_composites {i r : ℕ} (hi : 0 < i) (hr : 0 < r)
    (div : (2*r+1).totient ∣ i) : ¬ (2^(i+1)*r+1).Prime := by
  have co : Nat.Coprime 2 (2*r+1) := Nat.coprime_two_left.mpr ⟨r,rfl⟩
  have e : 2^i ≡ 1 [MOD 2*r+1] := by
    obtain ⟨u,hu⟩ := div
    rw [hu,pow_mul]
    simpa using (Nat.ModEq.pow_totient co).pow u
  have dv : 2*r+1 ∣ 2^(i+1)*r+1 := by
    rw [pow_succ,mul_assoc]
    apply Nat.modEq_zero_iff_dvd.mp
    have p := (e.mul_right (2*r)).add_right 1
    rw [one_mul] at p
    exact p.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl _))
  have le : 2*r+1 < 2^(i+1)*r+1 := by
    have h : 2 < 2^(i+1) := by
      simpa using Nat.pow_lt_pow_right (by decide : 1 < 2) (show 1 < i+1 by omega)
    exact Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_right h hr) _
  intro pr
  rcases pr.eq_one_or_self_of_dvd _ dv with g|g <;> omega

theorem shifted_holes : holes (fun d => (d+1).Prime) := by
  intro R n
  let B := (2*R+1).factorial
  have p : 0 < B := Nat.factorial_pos _
  let f := fun j : ℕ => B*(j+1)
  have inj : Function.Injective f := by
    intro i j h
    have z := Nat.eq_of_mul_eq_mul_left p (show B*(i+1) = B*(j+1) from h)
    omega
  refine ⟨(range (n+1)).image f, by rw [card_image_of_injective _ inj,card_range]; omega,?_⟩
  intro i hi r rp le
  obtain ⟨j,_,rfl⟩ := mem_image.mp hi
  have dv : (2*r+1).totient ∣ B := Nat.dvd_factorial (Nat.totient_pos.mpr (by omega))
    ((Nat.totient_le _).trans (by omega))
  exact simultaneous_composites (Nat.mul_pos p (Nat.succ_pos j)) rp (dvd_mul_of_dvd_left dv _)

/-- Uniformly for minimal covers built from shifted primes, the j-th
modulus is little-oh of 2^j. The quantifier does not assume existence. -/
theorem shifted {c : ℝ} (hc : 0 < c) :
    ∃ N : ℕ, ∀ (S : Finset ℕ) (a : ℕ → ℕ), Minimal S a → (∀ d ∈ S, (d+1).Prime) →
      ∀ m ∈ S, N ≤ (S.filter (· < m)).card → (m:ℝ) < c*2^(S.filter (· < m)).card :=
  sparse shifted_holes hc

#print axioms shifted
end
end Protected
