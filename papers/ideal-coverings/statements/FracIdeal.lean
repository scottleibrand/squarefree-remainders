import FracWeight

namespace Protected.IdealBound
open Finset Real Fractional Ideal
open scoped Classical
noncomputable section
variable {R : Type*} [CommRing R] [IsDedekindDomain R] [Infinite R] [Ring.HasFiniteQuotients R]

/-- Any common period is allowed, including the intersection of the ideals. -/
def missed (S : Finset ℕ) (I : ℕ → Ideal R) (r : ℕ → R) (J : Ideal R) :=
  (Nat.card {b : R ⧸ J // escape S I r b} : ℝ) / (absNorm J:ℝ)

theorem estimate {k β C : ℝ} (kp : 1 < k) (km : k ≤ 3) (good : 2^k-1 < β*(k-1))
    (up : upper R C) (s : ℕ) :
    ∃ M : ℕ, 2 ≤ M ∧ ∀ (S : Finset ℕ) (I : ℕ → Ideal R) (r : ℕ → R),
    copies S I s → (∀ i ∈ S, M ≤ absNorm (I i)) →
    ∀ J : Ideal R, J ≠ ⊥ → (∀ i ∈ S, J ≤ I i) →
      (1/2)*exp (-4 * bill β S I) ≤ missed S I r J := by
  obtain ⟨M,step⟩ := System.uniform kp km good C s
  refine ⟨max M 2,le_max_right _ _,?_⟩
  intro S I r cp big J jn h
  have _ := Ring.HasFiniteQuotients.finiteQuotient jn
  let _ := Fintype.ofFinite (R ⧸ J)
  obtain ⟨T,e⟩ := make (S := S) (I := I) fun i hi => (le_max_right _ _).trans (big i hi)
  unfold missed
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
  apply T.lower r h
  intro b
  rw [← T.budget r h b e β]
  apply step (T.model r h b) (T.bound r h b up) T.sorted (T.mult r h b cp)
  intro i hi
  rw [T.size r h b hi]
  exact (le_max_left _ _).trans (big i hi)

omit [Ring.HasFiniteQuotients R] in
theorem intersection {S : Finset ℕ} {I : ℕ → Ideal R} (big : ∀ i ∈ S, 2 ≤ absNorm (I i)) :
    S.inf I ≠ ⊥ ∧ ∀ i ∈ S, S.inf I ≤ I i := by
  refine ⟨?_,fun _ hi => inf_le hi⟩
  have ne : ∏ i ∈ S, I i ≠ 0 := prod_ne_zero_iff.mpr fun i hi v => by
    simpa [v] using big i hi
  exact fun e => ne (eq_bot_iff.mpr (Ideal.prod_le_inf.trans e.le))

#print axioms estimate
#print axioms intersection
end
end Protected.IdealBound
