import LawScales

/-! Coefficients a lie in [0,R]. Shifts are R^z a. Each observed
residue carries a prime square witness at one of these shifts. -/
namespace PairBound.Law
open Finset Real WeightedGap Correlation
open scoped Classical
noncomputable section

variable {P Q A U : Finset ℕ} {p t m k N X b d z T Y : ℕ} {f : Masks} {F G : Test} {B C α : ℝ}

open Triple
variable {R j q r n n' a c i w l : ℕ} {S H : Finset ℕ}

def mask (G : ℕ) (H : Finset ℕ) : Masks := fun p => H.image fun a => (G*a)%(p^2)

lemma mask_valid (G : ℕ) (H : Finset ℕ) (u : Primes P) : Valid 2 (mask G H) P := by
  refine ⟨u,?_⟩
  intro p hp t ht
  obtain ⟨a,_,rfl⟩ := mem_image.mp ht
  exact mem_range.mpr (Nat.mod_lt _ (pow_pos (u p hp).pos _))

lemma mask_card (G p : ℕ) (H : Finset ℕ) : (mask G H p).card ≤ H.card := card_image_le

structure Row (k R z n a q : ℕ) : Prop extends Witness (R^(137*k)) (R^(709*k)) n (R^z*a) q where
  coeff : a ≤ R
  lt : R^z*a < n

lemma row_of_hit (cap : ∀ a ∈ H, a ≤ R) (lo : ∀ a ∈ H, R^z*a < n)
    (hi : n ≤ R^(709*k)) (pr : q.Prime) (big : R^(137*k) < q)
    (h : n%(q^2) ∈ mask (R^z) H q) : ∃ a, Row k R z n a q := by
  obtain ⟨a,mem,e⟩ := mem_image.mp h
  have an := lo a mem
  have dv := (Nat.modEq_iff_dvd' an.le).mp e
  have sm := Nat.le_of_dvd (by omega : 0 < n-R^z*a) ((dvd_pow_self q (by decide : 2 ≠ 0)).trans dv)
  exact ⟨a,⟨pr,big,by omega,e⟩,cap a mem,an⟩

lemma Row.unit (s : Deck k j R) (u : Row k R z n a q) (ne : a ≠ c) (cr : c ≤ R) :
    ¬(q:ℤ) ∣ (n:ℤ)-↑(R^z*c:ℕ) := by
  obtain ⟨_,_,w⟩ := s.setup
  have rp := s.big
  have kp := s.kp
  have p : R ≤ R^(137*k) := Nat.le_self_pow (by omega : 137*k ≠ 0) _
  intro d
  have e := u.hit.of_dvd (dvd_pow_self q (by decide : 2 ≠ 0))
  exact apart w.power (by omega) p ne u.coeff cr z q u.prime u.large
    (e.trans (Nat.modEq_iff_dvd.mpr d).symm)

lemma Row.div (u : Row k R z n a q) : q^2 ∣ n-R^z*a :=
  (Nat.modEq_iff_dvd' u.lt.le).mp u.hit

lemma Row.pair (u : Row k R z n a q) (v : Row k R z n a r) (qr : q ≠ r) :
    (q*r)^2 ∣ n-R^z*a := by
  rw [mul_pow]
  exact (((Nat.coprime_primes u.prime v.prime).mpr qr).pow 2 2).mul_dvd_of_dvd_of_dvd u.div v.div

structure Duo (k R z n a b q r : ℕ) : Prop where
  first : Row k R z n a q
  second : Row k R z n b r
  qr : q ≠ r
  big : R^(423*k) < q*r

lemma Duo.ne (s : Deck k j R) (u : Duo k R z n a b q r) (hi : n ≤ R^(709*k)) :
    a ≠ b := by
  rintro rfl
  have rp := s.pos
  have l := u.first.lt
  have e := Nat.le_of_dvd (by omega : 0 < n-R^z*a) (u.first.pair u.second u.qr)
  have bound := Nat.pow_lt_pow_left u.big (by decide : 2 ≠ 0)
  rw [← pow_mul] at bound
  have g := Nat.pow_le_pow_right rp (by omega : 709*k ≤ 423*k*2)
  omega

structure Trio (k R z n a b c q r t : ℕ) : Prop where
  first : Row k R z n a q
  second : Row k R z n b r
  third : Row k R z n c t
  qr : q ≠ r
  qt : q ≠ t
  rt : r ≠ t
  minq : t ≤ q
  minr : t ≤ r
  small : q*r ≤ R^(286*k)

lemma Trio.distinct (s : Deck k j R) (u : Trio k R z n a b c q r t) (hi : n ≤ R^(709*k)) :
    a ≠ c ∨ b ≠ c := by
  by_contra! e
  obtain ⟨u1,u2⟩ := e
  subst a b
  have cp := ((Nat.coprime_primes u.first.prime u.third.prime).mpr u.qt).mul_left
    ((Nat.coprime_primes u.second.prime u.third.prime).mpr u.rt)
  have dv := (cp.pow 2 2).mul_dvd_of_dvd_of_dvd (u.first.pair u.second u.qr) u.third.div
  rw [← mul_pow] at dv
  have l := u.first.lt
  have e := Nat.le_of_dvd (by omega : 0 < n-R^z*c) dv
  have low := Nat.mul_le_mul (Nat.mul_le_mul u.first.large.le u.second.large.le) u.third.large.le
  have p := Nat.pow_le_pow_left low 2
  rw [← pow_add,← pow_add,← pow_mul] at p
  have kp := s.kp
  have rp := s.big
  have g := Nat.pow_lt_pow_right (by omega : 1 < R) (by omega : 709*k < (137*k+137*k+137*k)*2)
  omega

end
end PairBound.Law
