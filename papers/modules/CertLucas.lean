import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Data.Nat.Squarefree
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring

/-! Lucas certificates adapted from Squarefree-remainders/lean/Pratt.lean
in the same repository, with a 256-bit fuel bound. -/
namespace ShiftCertificates

def modPow (p f a n b : ℕ) : ℕ :=
  match f with
  | 0 => b
  | f+1 => if n = 0 then b else
    modPow p f (a*a%p) (n/2) (if n%2=0 then b else a*b%p)

theorem cast_pow (p f a n b : ℕ) (h : n < 2^f) :
    (modPow p f a n b : ZMod p) = (a : ZMod p)^n * b := by
  induction f generalizing a n b with
  | zero =>
    have hn : n = 0 := by simp at h; omega
    simp [modPow,hn]
  | succ f ih =>
    rw [modPow]
    split
    · subst n; simp
    · rw [pow_succ] at h
      rw [ih _ _ _ (by omega), ZMod.natCast_mod, Nat.cast_mul, ← pow_two, ← pow_mul]
      split
      · rw [show 2 * (n/2) = n by omega]
      · rw [ZMod.natCast_mod, Nat.cast_mul, ← mul_assoc, ← pow_succ, show 2 * (n/2)+1 = n by omega]

def Primes : List ℕ → Prop
  | [] => True
  | p :: ps => Nat.Prime p ∧ Primes ps

theorem mem_factor {q : ℕ} (hq : Nat.Prime q) (ps : List ℕ)
    (hp : Primes ps) (hd : q ∣ ps.prod) : q ∈ ps := by
  induction ps with
  | nil => exact (hq.not_dvd_one hd).elim
  | cons p ps ih =>
    rw [List.prod_cons,hq.dvd_mul] at hd
    rcases hd with h|h
    · exact List.mem_cons.mpr (.inl ((Nat.prime_dvd_prime_iff_eq hq hp.1).mp h))
    · exact List.mem_cons.mpr (.inr (ih hp.2 h))

theorem lucas {p : ℕ} (a : ℕ) (ps : List ℕ) (size : 1 < p ∧ p < 2^256)
    (eq : p-1 = ps.prod) (hp : Primes ps)
    (one : modPow p 256 a (p-1) 1 = 1)
    (other : ∀ q ∈ ps, modPow p 256 a ((p-1)/q) 1 % p ≠ 1) : Nat.Prime p := by
  have bound : p-1 < 2^256 := lt_of_le_of_lt (Nat.sub_le ..) size.2
  apply lucas_primality p (a : ZMod p)
  · have h := cast_pow p 256 a (p-1) 1 bound
    simpa [one] using h.symm
  intro q hq hd h
  rw [eq] at hd
  have e := cast_pow p 256 a ((p-1)/q) 1 (lt_of_le_of_lt (Nat.div_le_self ..) bound)
  rw [h,Nat.cast_one,mul_one] at e
  have v := congrArg ZMod.val e
  rw [ZMod.val_natCast,ZMod.val_one_eq_one_mod,Nat.mod_eq_of_lt size.1] at v
  exact other q (mem_factor hq ps hp hd) v

def cop : List ℕ → Bool
  | [] => true
  | q :: qs => (Nat.gcd q qs.prod == 1) && cop qs

theorem sf (ps : List ℕ) (h : Primes ps) (c : cop ps = true) : Squarefree ps.prod := by
  induction ps with
  | nil => exact squarefree_one
  | cons p ps ih =>
    simp only [cop, Bool.and_eq_true, beq_iff_eq] at c
    exact Nat.squarefree_mul_iff.mpr ⟨c.1,h.1.prime.squarefree,ih h.2 c.2⟩

theorem success {n : ℕ} (ps : List ℕ) (hp : Primes ps)
    (h : n = ps.prod ∧ cop ps = true) : Squarefree n := h.1.symm ▸ sf ps hp h.2
end ShiftCertificates
