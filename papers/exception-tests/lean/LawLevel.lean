import LawPair

/-! Measure the size of the two larger primes by their product.
No comparability assumption is needed within a triple. -/
namespace PairBound.Law
open Finset Real WeightedGap Correlation
open scoped Classical
noncomputable section

variable {P Q A U : Finset ℕ} {p t m k N X b d z T Y : ℕ} {f : Masks} {F G : Test} {B C α : ℝ}

open Triple
variable {R j q r n n' a c i w l : ℕ} {S H : Finset ℕ}

def span (k i m : ℕ) := i+m-(423*k+1)

structure Levels (k R i m q r t : ℕ) : Prop where
  ilo : 137*k ≤ i
  ihi : i ≤ 143*k
  mlo : 274*k ≤ m
  mhi : m ≤ 286*k
  tlo : R^i ≤ t
  thi : t ≤ R^(i+1)
  qlo : R^m ≤ q*r
  qhi : q*r ≤ R^(m+1)

lemma Trio.levels (s : Deck k j R) (u : Trio k R z n a b c q r t) :
    Levels k R (Nat.log R t) (Nat.log R (q*r)) q r t := by
  have pos := s.big
  have rp : 1 < R := by omega
  have t2 : t^2 ≤ R^(286*k) := by
    rw [sq];exact (Nat.mul_le_mul u.minq u.minr).trans u.small
  have tt : t ≤ R^(143*k) := by
    apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    rw [← pow_mul,show 143*k*2=286*k by omega];exact t2
  have a := Nat.pow_log_le_self R u.third.prime.ne_zero
  have z := Nat.pow_log_le_self R (Nat.mul_pos u.first.prime.pos u.second.prime.pos).ne'
  have v : R^(274*k) ≤ q*r := by
    rw [show 274*k=137*k+137*k by omega,pow_add]
    exact Nat.mul_le_mul u.first.large.le u.second.large.le
  exact ⟨Nat.le_log_of_pow_le rp u.third.large.le,(Nat.pow_le_pow_iff_right rp).mp (a.trans tt),
    Nat.le_log_of_pow_le rp v,(Nat.pow_le_pow_iff_right rp).mp (z.trans u.small),
    a,(Nat.lt_pow_succ_log_self rp _).le,z,(Nat.lt_pow_succ_log_self rp _).le⟩

lemma Levels.det (u : Levels k R i m q r t) (s : Deck k j R) :
    Triple.cost 12 (R^span k i m) (R^(709*k-2*i)) < ((q*r)^2)^12 := by
  have rp := s.big
  have kp := s.kp
  obtain ⟨a,b,c,d,_,_,lo,_⟩ := u
  apply lt_of_lt_of_le _ (Nat.pow_le_pow_left (Nat.pow_le_pow_left lo 2) 12)
  change (26:ℕ).factorial*((R^span k i m)^157*(R^(709*k-2*i))^14) < _
  apply (Nat.mul_le_mul_right _ (show (26:ℕ).factorial ≤ R^1 by simpa using s.large)).trans_lt
  simp only [← pow_mul,← pow_add]
  exact Nat.pow_lt_pow_right (by omega) (by unfold span;omega)

lemma Trio.same (s : Deck k j R) (u : Trio k R z n a b c q r t)
    (v : Trio k R z n' a b c q r t) (x : n ≤ R^(709*k)) (y : n' ≤ R^(709*k)) :
    n = n' := by
  have h := pair_mod u.first.toWitness u.second.toWitness v.first.toWitness v.second.toWitness u.qr
  have cop := (((Nat.coprime_primes u.first.prime u.third.prime).mpr u.qt).pow 2 2).mul_left
    (((Nat.coprime_primes u.second.prime u.third.prime).mpr u.rt).pow 2 2)
  have e := (Nat.modEq_and_modEq_iff_modEq_mul cop).mp ⟨h,u.third.hit.symm.trans v.third.hit⟩
  have pos := s.big
  have hi : R^(709*k) < q^2*r^2*t^2 := by
    apply (triple_high (by omega) s.kp (le_refl _)).trans_le
    rw [show (R^(137*k))^6 = (R^(137*k))^2*(R^(137*k))^2*(R^(137*k))^2 by ring]
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left u.first.large.le _)
      (Nat.pow_le_pow_left u.second.large.le _)) (Nat.pow_le_pow_left u.third.large.le _)
  exact e.eq_of_lt_of_lt (x.trans_lt hi) (y.trans_lt hi)

end
end PairBound.Law
