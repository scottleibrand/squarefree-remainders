import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Remove one prime from a common period. A residue modulo m | pN
either descends unchanged or removes at most one lift in a fibre. -/
namespace ResidueFloor

structure Flex (p N m : ℕ) : Prop where
  div : m ∣ N*p
  new : ¬m ∣ N

variable {p N m n x t a b i j : ℕ}

lemma Flex.quotient (f : Flex p N m) (pr : Nat.Prime p) :
    ∃ c, m*c = N*p ∧ ¬ p ∣ c := by
  obtain ⟨c,eq⟩ := f.div
  refine ⟨c,eq.symm,?_⟩
  rintro ⟨d,rfl⟩
  apply f.new
  refine ⟨d,Nat.mul_right_cancel pr.pos ?_⟩
  rw [eq,mul_comm p d,mul_assoc]

lemma Flex.shape (f : Flex p N m) (pr : Nat.Prime p) :
    m = N.gcd m * p := by
  obtain ⟨c,eq,h⟩ := f.quotient pr
  have pm := (pr.dvd_mul.mp (show p ∣ m*c by rw [eq];exact dvd_mul_left ..)).resolve_right h
  obtain ⟨d,rfl⟩ := pm
  have id : N = c*d := Nat.mul_right_cancel pr.pos (by rw [← eq];ac_rfl)
  have cop := (pr.coprime_iff_not_dvd.mpr h).symm
  rw [id,Nat.gcd_mul_right,cop.gcd_eq_one,one_mul,mul_comm p d]

lemma Flex.one (f : Flex p N m) (pr : Nat.Prime p)
    (hi : i < p) (hj : j < p)
    (same : x+N*i ≡ x+N*j [MOD m]) : i = j := by
  obtain ⟨c,eq,cp⟩ := f.quotient pr
  have pos : 0 < N := Nat.pos_of_ne_zero (by intro e;apply f.new;rw [e];simp)
  have e := Nat.ModEq.add_left_cancel (Nat.ModEq.refl x) same
  have d := e.mul_right' c
  rw [eq,show N*i*c=N*(i*c) by ring,show N*j*c=N*(j*c) by ring] at d
  have k := d.mul_left_cancel' pos.ne'
  exact (Nat.ModEq.cancel_right_of_coprime (pr.coprime_iff_not_dvd.mpr cp) k).eq_of_lt_of_lt hi hj

lemma Flex.bridge (f : Flex p N m) (g : Flex p N n)
    (pr : Nat.Prime p) (h : m ∣ x) (low : N.gcd n ∣ x) : n ∣ x := by
  obtain ⟨c,e,cp⟩ := f.quotient pr
  have nc : n ∣ x*c := g.div.trans (by rw [← e]; exact Nat.mul_dvd_mul_right h c)
  have np : 0 < n := Nat.pos_of_ne_zero (by
    intro hn
    have z := g.div
    rw [hn,zero_dvd_iff] at z
    have t := (Nat.mul_eq_zero.mp z).resolve_right pr.ne_zero
    exact g.new (by rw [t];simp))
  have gp := Nat.gcd_pos_of_pos_right N np
  obtain ⟨d,hd⟩ := low
  rw [hd] at nc
  have e' : N.gcd n * p ∣ N.gcd n * (d*c) := by
    rw [← g.shape pr, ← mul_assoc]
    exact nc
  have pd := (pr.dvd_mul.mp (Nat.dvd_of_mul_dvd_mul_left gp e')).resolve_right cp
  rw [hd]
  exact dvd_trans (dvd_of_eq (g.shape pr)) (Nat.mul_dvd_mul_left _ pd)

lemma Flex.join (f : Flex p N m) (g : Flex p N n)
    (pr : Nat.Prime p) (h : a ≡ b [MOD m]) (low : a ≡ b [MOD N.gcd n]) :
    a ≡ b [MOD n] := by
  rcases le_total a b with le|le
  · rw [Nat.modEq_iff_dvd' le] at h low ⊢
    exact f.bridge g pr h low
  exact ((Nat.modEq_iff_dvd' le).mpr (f.bridge g pr
    ((Nat.modEq_iff_dvd' le).mp h.symm) ((Nat.modEq_iff_dvd' le).mp low.symm))).symm

lemma Flex.meet (f : Flex p N m) (pr : Nat.Prime p) (lt : x < N)
    (h : x ≡ t [MOD N.gcd m]) : ∃ j < p, x + N*j ≡ t [MOD m] := by
  have np : 0 < N := by omega
  obtain ⟨y,hy,ht⟩ := Nat.chineseRemainder' h
  let e := y%(N*p)
  have eq : e ≡ y [MOD N*p] := Nat.mod_mod ..
  have z : e%N = x := (show e%N = x%N from
    (eq.of_dvd (dvd_mul_right ..)).trans hy).trans (Nat.mod_eq_of_lt lt)
  refine ⟨e/N,(Nat.div_lt_iff_lt_mul np).mpr ?_,?_⟩
  · rw [mul_comm];exact Nat.mod_lt _ (Nat.mul_pos np pr.pos)
  have id : e = x+N*(e/N) := by rw [← z,Nat.mod_add_div]
  rw [← id]
  exact (eq.of_dvd f.div).trans ht

end ResidueFloor
