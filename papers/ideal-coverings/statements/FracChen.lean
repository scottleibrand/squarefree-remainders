import FracDomain

/-! The weighted density conclusion of Chen, arXiv:2610.35139v1, with the
prime-ideal weights in Problem 6.3. Every index is a quotient cardinality.
Families can repeat ideals and distinct ideals can have the same index. -/

namespace Protected.IdealBound
open Finset Real Fractional Ideal
open scoped Classical
noncomputable section
variable {R : Type*} [CommRing R] [IsDedekindDomain R]

def Sufficient (R : Type*) [CommRing R] [IsDedekindDomain R] (s : ℕ) (β : ℝ) :=
  ∃ M : ℕ, ∀ (S : Finset ℕ) (I : ℕ → Ideal R) (r : ℕ → R),
    copies S I s → (∀ i ∈ S, M ≤ index (I i)) →
    (1/2)*exp (-4 * cost β S I) ≤ periodic S I r

variable [Ring.HasFiniteQuotients R]

theorem criterion {k β : ℝ} (kp : 1 < k) (km : k ≤ 3) (good : 2^k-1 < β*(k-1))
    (up : Mertens R) (s : ℕ) : Sufficient R s β := by
  rcases finite_or_infinite R with fin|inf
  · refine ⟨Nat.card R + 1,?_⟩
    intro S I r _ big
    have empty : S = ∅ := eq_empty_iff_forall_notMem.mpr fun i hi =>
      (Nat.not_succ_le_self _) ((big i hi).trans
        (Nat.card_le_card_of_surjective (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective))
    rw [empty,trivial_family]
    norm_num [cost]
  obtain ⟨C,m⟩ := extend up
  obtain ⟨M,two,h⟩ := estimate kp km good m s
  refine ⟨M,?_⟩
  intro S I r cp big
  obtain ⟨ne,le⟩ := intersection (S := S) (I := I) fun i hi => two.trans (big i hi)
  exact h S I r cp big _ ne le

/-- The exponent asked about in Problem 6.3. -/
theorem cube (up : Mertens R) (s : ℕ) : Sufficient R s 3 :=
  criterion (k := 21/10) (by norm_num) (by norm_num) (by linarith [below_three]) up s

/-- In fact the exponent can be pushed strictly below three. -/
theorem improved (up : Mertens R) (s : ℕ) : Sufficient R s (299/100) :=
  criterion (by norm_num) (by norm_num) below_three up s

#print axioms criterion
#print axioms cube
#print axioms improved
end
end Protected.IdealBound
