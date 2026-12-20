import Mathlib.NumberTheory.Bertrand
import Mathlib.RingTheory.Int.Basic
import Mathlib.Data.ZMod.Basic

/-! A controlled auxiliary prime avoiding a single integer.
Only Bertrand's postulate is needed. -/
namespace PairBound.Modular

variable {A N t B : ℕ} {K : ℤ}

theorem avoid (ap : 0 < A) (nn : 0 < N) (bound : N ≤ A^t) :
    ∃ P, Nat.Prime P ∧ A < P ∧ P ≤ 2^(t+1)*A ∧ ¬P ∣ N := by
  induction t generalizing A N with
  | zero =>
    have n : N = 1 := by rw [pow_zero] at bound; omega
    obtain ⟨p,pr,l,h⟩ := Nat.exists_prime_lt_and_le_two_mul A ap.ne'
    exact ⟨p,pr,l,h,n.symm ▸ pr.not_dvd_one⟩
  | succ t ih =>
    obtain ⟨p,pr,l,h⟩ := Nat.exists_prime_lt_and_le_two_mul A ap.ne'
    by_cases d : p ∣ N
    · obtain ⟨M,rfl⟩ := d
      have ms : M ≤ (2*A)^t := by
        apply le_trans (b:=A^t)
        · apply Nat.le_of_mul_le_mul_left _ pr.pos
          rw [pow_succ'] at bound
          exact bound.trans (Nat.mul_le_mul_right _ l.le)
        exact Nat.pow_le_pow_left (by omega) _
      obtain ⟨q,qr,lo,hi,nq⟩ := ih (by omega) (Nat.pos_of_mul_pos_left nn) ms
      refine ⟨q,qr,by omega,?_,?_⟩
      · rw [pow_succ,mul_assoc]
        exact hi
      intro dv
      exact nq ((qr.dvd_mul.mp dv).resolve_left
        (fun d' => (h.trans_lt lo).not_ge (Nat.le_of_dvd pr.pos d')))
    exact ⟨p,pr,l,h.trans (Nat.mul_le_mul_right _
      (Nat.le_self_pow (by omega : t+1+1 ≠ 0) 2)),d⟩

theorem auxiliary (ap : 0 < A) (budget : 2^(t+1)*A ≤ B)
    (kn : K ≠ 0) (ks : (3*K).natAbs ≤ A^t) :
    ∃ P, Nat.Prime P ∧ A < P ∧ P ≤ B ∧ IsCoprime (P:ℤ) (3*K) ∧ (K:ZMod P) ≠ 0 := by
  have nn := Int.natAbs_pos.mpr (mul_ne_zero (by decide : (3:ℤ) ≠ 0) kn)
  obtain ⟨p,pr,lo,hi,d⟩ := avoid ap nn ks
  refine ⟨p,pr,lo,hi.trans budget,?_,?_⟩
  · rw [Int.isCoprime_iff_nat_coprime,Int.natAbs_natCast]
    exact pr.coprime_iff_not_dvd.mpr d
  intro e
  apply d
  have k := (ZMod.intCast_zmod_eq_zero_iff_dvd K p).mp e
  simpa only [Int.natAbs_natCast] using
    Int.natAbs_dvd_natAbs.mpr (dvd_mul_of_dvd_right k (3:ℤ))

end PairBound.Modular
