import PairUniform

/-! Prime square witnesses, with CRT uniqueness when the product of
the two moduli exceeds the entire search range. -/
namespace PairBound
open Finset

structure Witness (L U n a q : ℕ) : Prop where
  prime : q.Prime
  large : L < q
  small : q ≤ U
  hit : a ≡ n [MOD q^2]

def twin (L U a b n : ℕ) := ∃ q r, Witness L U n a q ∧ Witness L U n b r

variable {L U n m a b q r s t R X V : ℕ}

lemma pair_diff (u : Witness L U n a q) (v : Witness L U n b r)
    (ab : a ≠ b) (aL : a ≤ L) (bL : b ≤ L) : q ≠ r := by
  rintro rfl
  have t := u.large.trans_le (Nat.le_self_pow (by decide : 2 ≠ 0) q)
  exact ab ((u.hit.trans v.hit.symm).eq_of_lt_of_lt (aL.trans_lt t) (bL.trans_lt t))

lemma pair_mod (u : Witness L U n a q) (v : Witness L U n b r)
    (u' : Witness L U m a q) (v' : Witness L U m b r) (qr : q ≠ r) :
    n ≡ m [MOD q^2*r^2] := by
  have cop := (((Nat.coprime_primes u.prime v.prime).mpr qr).pow_left 2).pow_right 2
  exact (Nat.modEq_and_modEq_iff_modEq_mul cop).mp
    ⟨u.hit.symm.trans u'.hit,v.hit.symm.trans v'.hit⟩

lemma pair_same (u : Witness L U n a q) (v : Witness L U n b r)
    (u' : Witness L U m a s) (_v' : Witness L U m b t)
    (qr : q ≠ r) (cross : q*t = s*r) : q = s ∧ r = t := by
  have d : q ∣ s*r := cross ▸ dvd_mul_right q t
  have h : q = s := by
    rcases u.prime.dvd_mul.mp d with f|f
    · exact ((Nat.dvd_prime u'.prime).mp f).resolve_left u.prime.ne_one
    · exact (qr (((Nat.dvd_prime v.prime).mp f).resolve_left u.prime.ne_one)).elim
  exact ⟨h,Nat.mul_left_cancel u'.prime.pos (by rw [h] at cross; exact cross.symm)⟩

lemma pair_unique (u : Witness L U n a q) (v : Witness L U n b r)
    (u' : Witness L U m a s) (v' : Witness L U m b t)
    (qr : q ≠ r) (cross : q*t = s*r) (x : X < L^4) (hn : n ≤ X) (hm : m ≤ X) :
    n = m := by
  obtain ⟨rfl,rfl⟩ := pair_same u v u' v' qr cross
  have high : X < q^2*r^2 := x.trans_le (by
    rw [show L^4 = L^2*L^2 by ring]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left u.large.le 2) (Nat.pow_le_pow_left v.large.le 2))
  exact (pair_mod u v u' v' qr).eq_of_lt_of_lt (hn.trans_lt high) (hm.trans_lt high)

def pt (n a b q r : ℕ) : Point := ⟨q,r,↑((n-b)/r^2:ℕ),↑((n-a)/q^2:ℕ)⟩

lemma Witness.factor (u : Witness L U n a q) (lt : a < n) :
    q^2*((n-a)/q^2) = n-a :=
  Nat.mul_div_cancel' ((Nat.modEq_iff_dvd' lt.le).mp u.hit)

lemma Witness.cofactor (u : Witness L U n a q) (lt : a < n)
    (hn : n ≤ X) (le : X ≤ L^2*V) :
    0 < (n-a)/q^2 ∧ (n-a)/q^2 ≤ V := by
  have qp := u.prime.pos
  have e := u.factor lt
  constructor
  · by_contra! h
    rw [Nat.eq_zero_of_le_zero h,mul_zero] at e
    omega
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < q^2)
  rw [e]
  exact le_trans (by omega : n-a ≤ X) (le.trans
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left u.large.le 2)))

lemma int_factor (u : Witness L U n a q) (lt : a < n) :
    (q:ℤ)^2 * ↑((n-a)/q^2:ℕ) = (n:ℤ)-a := by
  rw [← Nat.cast_sub lt.le]
  exact_mod_cast u.factor lt

lemma point_equation (u : Witness L U n a q) (v : Witness L U n b r)
    (an : a < n) (bn : b < n) : eqn false (pt n a b q r) = (b:ℤ)-a := by
  change (q:ℤ)^2 * ↑((n-a)/q^2:ℕ) - (r:ℤ)^2 * ↑((n-b)/r^2:ℕ) = _
  rw [int_factor u an,int_factor v bn]
  ring

end PairBound
