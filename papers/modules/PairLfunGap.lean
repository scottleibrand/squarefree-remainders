import PairLfunRoots

/-! On multiplying Q by one monic irreducible P, exactly the
first missing power of P becomes available as a new marker.
Its degree fixes the unique extension to count. -/
namespace PairLfun
open Finset Polynomial
open scoped Classical
noncomputable section
variable {F K : Type*} [Field F] [Field K] {P Q : F[X]} {c b : F}
open Module
variable {m : ℕ}

lemma gap_exists (ir : Irreducible P) (nq : Q ≠ 0) :
    ∃ m : ℕ, P^m ∣ Q ∧ ¬ P^(m+1) ∣ Q := by
  let m := Nat.findGreatest (fun k => P^k ∣ Q) Q.natDegree
  have hp : P^m ∣ Q := Nat.findGreatest_spec (P:=fun k => P^k ∣ Q)
    (Nat.zero_le Q.natDegree) (by simp)
  refine ⟨m,hp,?_⟩
  intro dv
  have b := natDegree_le_of_dvd dv nq
  rw [natDegree_pow] at b
  have d := (Nat.le_mul_of_pos_right (m+1) ir.natDegree_pos).trans b
  exact Nat.findGreatest_is_greatest (show m < m+1 by omega) d dv

lemma new_power {R : F[X]} (mp : P.Monic) (ip : Irreducible P)
    (mr : R.Monic) (ir : Irreducible R)
    (lo : P^m ∣ Q) (hi : ¬ P^(m+1) ∣ Q) (k : ℕ) :
    (R^k ∣ P*Q ∧ ¬R^k ∣ Q) ↔ R = P ∧ k = m+1 := by
  by_cases same : R = P
  · subst R
    have cut (r : ℕ) : P^r ∣ Q ↔ r ≤ m := by
      constructor
      · intro dvd
        by_contra! fail
        exact hi ((pow_dvd_pow P (Nat.succ_le_of_lt fail)).trans dvd)
      exact fun le => (pow_dvd_pow P le).trans lo
    cases k with
    | zero => simp
    | succ k =>
      have p : P^(k+1) ∣ P*Q ↔ k ≤ m := by
        rw [pow_succ',mul_dvd_mul_iff_left mp.ne_zero,cut]
      rw [p,cut]
      simp only [true_and]
      omega
  have nd : ¬ R ∣ P := fun dv => same
    (eq_of_monic_of_associated mr mp ((ir.dvd_irreducible_iff_associated ip).mp dv))
  exact iff_of_false (fun h => h.2 (ir.prime.pow_dvd_of_dvd_mul_left k nd h.1))
    (fun h => same h.1)

lemma mark_new [Algebra F K] [Finite K] (mp : P.Monic) (ip : Irreducible P)
    (lo : P^m ∣ Q) (hi : ¬ P^(m+1) ∣ Q) (x : K) :
    (mark F x ∣ P*Q ∧ ¬mark F x ∣ Q) ↔
      minpoly F x = P ∧ finrank F K = (m+1)*P.natDegree := by
  have ix := IsIntegral.of_finite F x
  have deg := mark_degree F x
  rw [mark,natDegree_pow] at deg
  rw [mark,new_power mp ip (minpoly.monic ix) (minpoly.irreducible ix) lo hi,← deg]
  refine and_congr_right fun same => ?_
  rw [same]
  exact ⟨fun e => congrArg (· * P.natDegree) e,Nat.mul_right_cancel ip.natDegree_pos⟩

#print axioms mark_new
end
end PairLfun
