import PairCertificateBound
import PairLifts

/-! First sum over primes for a single translated quadruple. There
are uniformly boundedly many exceptional primes in (V,2V]. -/
namespace PairEnergy
open Finset
open scoped Classical
noncomputable section
open PairLifts (primes)
variable {Q V Z H X U q v a : ℕ} {n : Quad} {t : ℤ} {L : Finset ℕ} {S : Finset (ℕ × ℕ)}

open PairCertificate (FieldQ witness)

def localCount (v Z : ℕ) (n : Quad) :=
  (placements (v^2) Z).filter fun u => u.1 = n

def polynomialLaws :=
  (∀ n : Quad, (P n).natDegree ≤ 6) ∧
  (∀ {q : ℕ} {n : Quad} {a : ℕ}, admissible q n a → (P n).eval (a:ℤ) ≡ 0 [ZMOD q]) ∧
  (∀ {n : Quad} {v Z : ℕ}, v.Prime → 2*Z < v → n ∈ quads (Icc 1 (2*Z)) → good n →
     (P n).map (Int.castRingHom (ZMod v)) ≠ 0) ∧
  (∀ {n : Quad}, good n → ∀ z : FieldQ, Polynomial.aeval z (P n) = 0 →
     Polynomial.aeval z (P n).derivative ≠ 0)

lemma local_upper (laws : polynomialLaws) (v Z : ℕ) (n : Quad) :
    (localCount v Z n).card ≤ (PairLifts.roots (P n) v).card := by
  apply card_le_card_of_injOn Prod.snd
  · intro x m
    obtain ⟨h,rfl'⟩ := mem_filter.mp m
    obtain ⟨a,b⟩ := mem_filter.mp h
    rw [rfl'] at b
    have hit := (laws.2.1 b).symm
    rw [Int.modEq_iff_dvd,sub_zero,Nat.cast_pow] at hit
    exact PairLifts.mem_roots_iff.mpr ⟨mem_range.mp (mem_product.mp a).2,hit⟩
  intro x m y h eq
  exact Prod.ext ((mem_filter.mp m).2.trans (mem_filter.mp h).2.symm) eq

lemma per_tuple (laws : polynomialLaws) (vp : 4 ≤ V) (gap : 2*Z ≤ V)
    (box : n ∈ quads (Icc 1 (2*Z))) :
    (∑ v ∈ primes V, (localCount v Z n).card) ≤ (6+24*190)*V := by
  by_cases ok : good n
  · have small := laws.1 n
    have pos := PairCertificate.nonzero small (laws.2.2.2 ok)
    have h := PairCertificate.height (B:=2*V) (by omega) (by omega) box
    have size := PairCertificate.bound (by omega : 8 ≤ 2*V) h small
    apply (sum_le_sum (s:=primes V) fun v _ => local_upper laws v Z n).trans
    apply PairLifts.average small (by omega) (Int.natAbs_pos.mpr pos) size
    · intro v m
      obtain ⟨⟨above,_⟩,pr⟩ := PairLifts.prime_mem.mp m
      exact laws.2.2.1 pr (gap.trans_lt above) box ok
    intro v _ a ha mult
    exact PairCertificate.forced small
      (dvd_trans (dvd_pow_self (v:ℤ) (by decide : 2 ≠ 0)) (PairLifts.mem_roots_iff.mp ha).2) mult
  have empty (v : ℕ) : localCount v Z n = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro x m
    obtain ⟨a,e⟩ := mem_filter.mp m
    exact ok (e ▸ (mem_filter.mp a).2.1)
  simp [empty]

def averaged : Prop := ∀ {V Z : ℕ}, 4 ≤ V → 2*Z ≤ V →
    (∑ v ∈ primes V, translations (v^2) Z) ≤ 73056*V*Z^4

theorem average_of (laws : polynomialLaws) : averaged := by
  intro V Z vp gap
  let T := quads (Icc 1 (2*Z))
  have sum (v : ℕ) : translations (v^2) Z = ∑ n ∈ T, (localCount v Z n).card :=
    card_eq_sum_card_fiberwise (f:=Prod.fst) fun _ m => (mem_product.mp (mem_filter.mp m).1).1
  have size : T.card = (2*Z)^4 := by
    unfold T quads
    rw [card_product,card_product,Nat.card_Icc]
    simp only [Nat.add_sub_cancel]
    ring
  simp_rw [sum]
  rw [sum_comm]
  apply (sum_le_sum (s:=T) fun _ m => per_tuple laws vp gap m).trans
  rw [sum_const,smul_eq_mul,size]
  exact le_of_eq (by ring)

#print axioms average_of
end
end PairEnergy
