import ModPowers

/-! A uniform, finite estimate. Both points and their shifts are
allowed to vary with the large parameter. No asymptotic notation. -/
namespace PairBound.Modular
open Finset

variable {R D Q B Y k j i : ℕ}

lemma costs (rp : 128 ≤ R) (dp : 0 < D) (yp : 0 < Y)
    (code : D*Q ≤ R^(15*k+3)) (budget : B*Y^2 ≤ R^(18*k+11)) :
    (2*D+1)*(4*R+1)*Q + (R+1)^2*(4*B)*(2*R)*(2*R^2*Y^2+1) ≤ R^(18*k+18) := by
  have pos : 0 < R := by omega
  have special : (2*D+1)*(4*R+1)*Q ≤ R^(18*k+17) := by
    calc
      _ ≤ (3*D)*(5*R)*Q := by gcongr <;> omega
      _ = 15*R*(D*Q) := by ring
      _ ≤ R*R*R^(15*k+3) := Nat.mul_le_mul (Nat.mul_le_mul_right _ (by omega)) code
      _ = R^(15*k+5) := by ring
      _ ≤ _ := Nat.pow_le_pow_right pos (by omega)
  have large : 0 < R^2*Y^2 := by positivity
  have regular : (R+1)^2*(4*B)*(2*R)*(2*R^2*Y^2+1) ≤ R^(18*k+17) := by
    calc
      _ ≤ (2*R)^2*(4*B)*(2*R)*(3*R^2*Y^2) := by
        apply Nat.mul_le_mul
        · gcongr;omega
        rw [mul_assoc 2,mul_assoc 3]
        omega
      _ = 96*R^5*(B*Y^2) := by ring
      _ ≤ R*R^5*R^(18*k+11) := Nat.mul_le_mul (Nat.mul_le_mul_right _ (by omega)) budget
      _ = _ := by ring
  apply (Nat.add_le_add special regular).trans
  rw [← two_mul,pow_succ' R (18*k+17)]
  exact Nat.mul_le_mul_right _ (by omega)

theorem uniform {ι : Type} {p : ι → Point} {S : Finset ι} {h : ℤ}
    (s : Strong k j R) (kp : 2 ≤ k) (lo : 9*k ≤ i) (hi : i ≤ 12*k)
    (box : ∀ t ∈ S, Box R (R^(30*k)) (R^(i+1)) (R^(30*k-2*i)) (p t))
    (inj : simple p S) (nz : h ≠ 0) (small : h.natAbs ≤ R)
    (eq : ∀ t ∈ S, eqn false (p t) = h)
    (pr : ∀ t ∈ S, Primes (R^i) (p t))
    (one : ∀ i ∈ S, ∀ j ∈ S, (p i).u = (p j).u → (p i).s = (p j).s → i = j) :
    S.card ≤ R^(18*k+18) := by
  have rp := s.large
  have pos : 0 < R := by omega
  apply (all_count (parameters s kp lo hi) inj box pr nz small eq one).trans
  apply costs (k:=k) rp (by positivity) (by positivity)
  · rw [← pow_add]
    apply Nat.pow_le_pow_right pos
    unfold codeExp
    omega
  rw [← pow_mul,← pow_add]
  apply Nat.pow_le_pow_right pos
  unfold auxExp gridExp
  omega

end PairBound.Modular
