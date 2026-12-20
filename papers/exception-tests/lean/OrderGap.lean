import ExponentialGap
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Nat.ChineseRemainder

/-! Specialize the gap lemma to prime squares that divide a shifted integer.
No assumptions about the frequency of Wieferich primes enter the argument. -/
namespace ShiftGap
open Finset

def Allowed (q : ℕ) : Prop := Nat.Prime q ∧ 2 < q

def Hit (q n e : ℕ) : Prop := 2^e ≡ n [MOD q^2]

def Blocks (s : Finset ℕ) (n e : ℕ) : Prop := ∃ q ∈ s, Hit q n e

def Covers (s : Finset ℕ) (n : ℕ) : Prop := ∀ e, Blocks s n e

def NoSmallCover (r n : ℕ) : Prop :=
  ∀ s : Finset ℕ, (∀ q ∈ s, Allowed q) → s.card < r → ¬ Covers s n

noncomputable def period (q : ℕ) := orderOf (2 : ZMod (q^2))

theorem finOrder {q : ℕ} (h : Allowed q) : IsOfFinOrder (2 : ZMod (q^2)) := by
  have hq := h.2
  let _ : NeZero (q^2) := ⟨by positivity⟩
  have h2 := (Nat.coprime_primes Nat.prime_two h.1).mpr (by omega)
  have hu := (ZMod.isUnit_iff_coprime 2 (q^2)).mpr (h2.pow_right 2)
  simpa using hu.isOfFinOrder

theorem periodic {q e a : ℕ} (h : Allowed q) :
    2^e ≡ 2^a [MOD q^2] ↔ e ≡ a [MOD period q] := by
  rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat,
    (finOrder h).pow_eq_pow_iff_modEq]
  rfl

theorem oneFactor (n q : ℕ) (h : Allowed q) :
    ∃ p : ℂ × ℂ, ∀ e, Hit q n e ↔ p.1 ^ e = p.2 := by
  by_cases ex : ∃ a, Hit q n a
  · obtain ⟨a,ha⟩ := ex
    have hd : period q ≠ 0 := (finOrder h).orderOf_pos.ne'
    have hz := Complex.isPrimitiveRoot_exp _ hd
    let z := Complex.exp (2 * Real.pi * Complex.I / period q)
    refine ⟨(z, z ^ a), ?_⟩
    intro e
    have he := (hz.isOfFinOrder hd).pow_eq_pow_iff_modEq (n := e) (m := a)
    rw [← hz.eq_orderOf] at he
    exact (show Hit q n e ↔ 2^e ≡ 2^a [MOD q^2] from
      ⟨fun h' => Nat.ModEq.trans h' (Nat.ModEq.symm ha),
       fun h' => Nat.ModEq.trans h' ha⟩).trans ((periodic h).trans he.symm)
  · refine ⟨(1,0), fun e => ?_⟩
    simp [show ¬Hit q n e from fun he => ex ⟨_,he⟩]

theorem factors (n : ℕ) (s : Finset ℕ) (hs : ∀ q ∈ s, Allowed q) :
    ∃ us : Terms, us.length = s.card ∧ ∀ e,
      (∃ p ∈ us, p.1 ^ e = p.2) ↔ Blocks s n e := by
  induction s using Finset.induction_on with
  | empty => exact ⟨[], by simp [Blocks]⟩
  | @insert q s hq ih =>
    obtain ⟨us,hu,he⟩ := ih (fun p hp => hs p (mem_insert_of_mem hp))
    obtain ⟨p,hp⟩ := oneFactor n q (hs q (mem_insert_self ..))
    refine ⟨p :: us,by simp [hu,hq],fun e => ?_⟩
    simp [he,← hp, Blocks] at *

theorem eventualCover {n b : ℕ} {s : Finset ℕ} (hs : ∀ q ∈ s, Allowed q)
    (h : ∀ i, Blocks s n (b+i)) : Covers s n := by
  let D := ∏ q ∈ s, period q
  have pos : 0 < D := prod_pos (fun q hq => (finOrder (hs q hq)).orderOf_pos)
  intro a
  have hle : b ≤ a + b * D := by
    have hb := Nat.le_mul_of_pos_right b pos
    omega
  obtain ⟨q,hq,hb⟩ := h (a+b*D-b)
  rw [Nat.add_sub_of_le hle] at hb
  have dvd : period q ∣ D := dvd_prod_of_mem period hq
  have eq : a ≡ a+b*D [MOD period q] :=
    (Nat.modEq_iff_dvd' (by omega)).mpr (by
      rw [Nat.add_sub_cancel_left]; exact dvd_mul_of_dvd_right dvd b)
  exact ⟨q,hq,Nat.ModEq.trans ((periodic (hs q hq)).mpr eq) hb⟩

/-- Every noncover misses a site in every block of 2^r consecutive exponents. -/
theorem escape {n : ℕ} (b : ℕ) {s : Finset ℕ} (hs : ∀ q ∈ s, Allowed q)
    (nc : ¬ Covers s n) : ∃ i < 2^s.card, ¬ Blocks s n (b+i) := by
  by_contra! hf
  apply nc
  obtain ⟨us,hu,he⟩ := factors n s hs
  apply eventualCover (b:=b) hs
  intro i
  exact (he _).mp (gap us b (fun j hj => (he _).mpr (hf j (by rwa [hu] at hj))) i)

theorem primeWitness {n e : ℕ} (hn : Odd n) (he : 0 < e) (hlt : 2^e < n)
    (bad : ¬Squarefree (n-2^e)) : ∃ q, Allowed q ∧ Hit q n e ∧ q^2 ∣ n-2^e := by
  rw [Nat.squarefree_iff_prime_squarefree] at bad
  push Not at bad
  obtain ⟨q,hq,hdiv⟩ := bad
  rw [← pow_two] at hdiv
  have ne : q ≠ 2 := by
    intro eq
    subst q
    have h2 : 2 ∣ n-2^e := dvd_trans (by decide : 2 ∣ (2:ℕ)^2) hdiv
    have hsum := dvd_add h2 (dvd_pow_self 2 he.ne')
    rw [Nat.sub_add_cancel hlt.le] at hsum
    have := Nat.odd_iff.mp hn
    have := Nat.dvd_iff_mod_eq_zero.mp hsum
    omega
  have := hq.two_le
  exact ⟨q,⟨hq,by omega⟩,(Nat.modEq_iff_dvd' hlt.le).mpr hdiv,hdiv⟩

end ShiftGap
