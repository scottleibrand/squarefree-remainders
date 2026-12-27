import RepairTail

namespace Repair
open Finset Real Filter
open scoped Classical Topology
noncomputable section

open PairBound PairBound.Law PairBound.Correlation WeightedGap
variable {P A S H U : Finset ℕ} {p q n x i k a b t z r d N M L T j K : ℕ}
variable {f : Masks} {F G : Test} {B C α η X Y : ℝ}

open PairBound.Law.Far PairBound.Law.Runs
variable {D E : Record}
open ShiftGap

lemma tape (inc : ∀ e ∈ U, 2^e ∈ H) (p : ℕ) (e : ℕ) (he : e ∈ U) :
    2^e%(p^2) ∈ mask 1 H p := mem_image.mpr ⟨_,inc e he,by rw [one_mul]⟩

lemma prime_tail (_tp : 2 ≤ T) (tm : T ≤ M) :
    primes T ∪ (primes M \ primes T) = primes M ∧
    ∀ p ∈ primes M \ primes T, T < p := by
  have sub : primes T ⊆ primes M :=
    fun p hp => covers tm p (primes_ok _ _ hp) (mem_Icc.mp (mem_filter.mp hp).1).2
  refine ⟨union_sdiff_of_subset sub,?_⟩
  intro p hp
  obtain ⟨m,o⟩ := mem_sdiff.mp hp
  exact lt_of_not_ge (fun pt => o (covers (le_refl T) p (primes_ok _ _ m) pt))

/-- A relative truncation bound, uniform in all larger finite cutoffs. -/
theorem truncate (w : Bank (primes T) U A Y) (tp : 2 ≤ T) (tm : T ≤ M)
    (inc : ∀ e ∈ U, 2^e ∈ H) (height : ∀ e ∈ U, (2:ℝ)^e ≤ X)
    (xp : 1 < X) (ep : 0 < η) (cut : ⌊X^η⌋₊ ≤ T) (j : ℕ) :
    prob (mask 1 H) j U (primes T) ≤ prob (mask 1 H) j U (primes M) ∧
    prob (mask 1 H) j U (primes M) - prob (mask 1 H) j U (primes T) ≤
      1/(T:ℝ) * (H.card*(1+Y^4)^(width η)) * prob (mask 1 H) j U (primes M) := by
  let S := primes M \ primes T
  obtain ⟨eq,l⟩ := prime_tail tp tm
  have good := mask_valid 1 H (primes_ok M)
  have v : Valid 2 (mask 1 H) (primes T ∪ S) := by rw [show primes T ∪ S = _ from eq];exact good
  have ord (p) (hp : p ∈ S) : 2 < p ∧ ∀ q ∈ primes T, q < p :=
    ⟨tp.trans_lt (l p hp),fun q hq => (mem_Icc.mp (mem_filter.mp hq).1).2.trans_lt (l p hp)⟩
  have filt (p) (hp : p ∈ S) (t) (_ : t ∈ mask 1 H p) :
      (U.filter fun e => 2^e%(p^2) = t).card ≤ width η :=
    one_prime xp ep (Nat.lt_of_floor_lt (cut.trans_lt (l p hp)))
      ⟨primes_ok _ _ (mem_sdiff.mp hp).1,(ord p hp).1⟩ height t
  have a := series w v (fun p _ => tape inc p) ord
    (fun p _ => Nat.cast_le.mpr (mask_card 1 p H)) filt (by positivity) j
  rw [show primes T ∪ S = _ from eq] at a
  have nonneg : 0 ≤ prob (mask 1 H) j U (primes M) := positive good fun _ => (unit ..).1
  exact ⟨a.1,a.2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (upper (by omega : 0 < T) l) (by positivity)) nonneg)⟩

#print axioms truncate
end
end Repair
