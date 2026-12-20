import TripleMod
import PairWitness

/-! Three different shifted integers, each divisible by a prime square
in the same band. -/
namespace PairBound.Triple
open Finset
open scoped Classical

variable {S T : Finset ℕ} {a b c n n' q r t Q V U W R L Z H X M k j i d l : ℕ}

def Away (Q a b : ℕ) := ∀ q, q.Prime → Q < q → ¬a ≡ b [MOD q]

lemma Away.small (ne : a ≠ b) (al : a ≤ Q) (bl : b ≤ Q) : Away Q a b :=
  fun _ _ l e => ne (e.eq_of_lt_of_lt (al.trans_lt l) (bl.trans_lt l))

lemma Away.pair (h : Away Q a b) (u : Witness Q V n a q) (v : Witness Q V n b r) : q ≠ r := by
  rintro rfl
  exact h q u.prime u.large ((u.hit.trans v.hit.symm).of_dvd (dvd_pow_self q (by decide : 2 ≠ 0)))

structure Off (Q a b c : ℕ) : Prop where
  ab : a ≠ b
  sa : Away Q a b
  sb : Away Q b c
  sc : Away Q a c

lemma Off.small (ab : a ≠ b) (bc : b ≠ c) (ac : a ≠ c)
    (al : a ≤ Q) (bl : b ≤ Q) (cl : c ≤ Q) : Off Q a b c :=
  ⟨ab,.small ab al bl,.small bc bl cl,.small ac al cl⟩

structure Hit (Q V a b c n q r t : ℕ) : Prop where
  first : Witness Q V n a q
  second : Witness Q V n b r
  third : Witness Q V n c t

def triple (Q V a b c n : ℕ) := ∃ q r t, Hit Q V a b c n q r t

lemma Hit.qr (w : Hit Q V a b c n q r t) (f : Off Q a b c) : q ≠ r :=
  f.sa.pair w.first w.second

lemma Hit.unique (w : Hit Q V a b c n q r t) (v : Hit Q V a b c n' q r t)
    (f : Off Q a b c) (low : X < Q^6) (hn : n ≤ X) (hn' : n' ≤ X) : n = n' := by
  have qt := f.sc.pair w.first w.third
  have rt := f.sb.pair w.second w.third
  have co := (((Nat.coprime_primes w.first.prime w.third.prime).mpr qt).pow 2 2).mul_left
    (((Nat.coprime_primes w.second.prime w.third.prime).mpr rt).pow 2 2)
  have e := (Nat.modEq_and_modEq_iff_modEq_mul co).mp
    ⟨pair_mod w.first w.second v.first v.second (w.qr f),w.third.hit.symm.trans v.third.hit⟩
  have h : X < q^2*r^2*t^2 := by
    apply low.trans_le
    rw [show Q^6 = Q^2*Q^2*Q^2 by ring]
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left w.first.large.le _)
      (Nat.pow_le_pow_left w.second.large.le _)) (Nat.pow_le_pow_left w.third.large.le _)
  exact e.eq_of_lt_of_lt (hn.trans_lt h) (hn'.trans_lt h)

lemma Hit.unit (w : Hit Q V a b c n q r t) (f : Off Q a b c) :
    ¬(q:ℤ) ∣ (n:ℤ)-c := by
  intro d
  have s := (Nat.modEq_iff_dvd.mpr d : c ≡ n [MOD q])
  have e := w.first.hit.of_dvd (dvd_pow_self q (by decide : 2 ≠ 0))
  exact f.sc q w.first.prime w.first.large (e.trans s.symm)

theorem cheap (f : Off Q a b c) (low : X < Q^6) (size : ∀ n ∈ S, n ≤ X)
    (hit : ∀ n ∈ S, triple Q V a b c n) : S.card ≤ V^3 := by
  unfold triple at hit
  choose! u v w o using hit
  let key (n) := (u n,v n,w n)
  have maps : Set.MapsTo key ↑S ↑(Icc 1 V ×ˢ Icc 1 V ×ˢ Icc 1 V) := by
    intro n hn
    obtain ⟨x,y,z⟩ := o n hn
    exact mem_product.mpr ⟨mem_Icc.mpr ⟨x.prime.pos,x.small⟩,
      mem_product.mpr ⟨mem_Icc.mpr ⟨y.prime.pos,y.small⟩,mem_Icc.mpr ⟨z.prime.pos,z.small⟩⟩⟩
  have inj : Set.InjOn key ↑S := by
    intro n hn m hm e
    have s := o n hn
    simp only [key,Prod.mk.injEq] at e
    rw [e.1,e.2.1,e.2.2] at s
    exact s.unique (o m hm) f low (size n hn) (size m hm)
  apply (card_le_card_of_injOn key maps inj).trans
  rw [card_product,card_product,Nat.card_Icc,Nat.add_sub_cancel]
  exact le_of_eq (by ring)

end PairBound.Triple
