import FracChart

namespace Protected.IdealBound
open Finset Real Fractional Ideal
open scoped Classical
noncomputable section
variable {R : Type*} [CommRing R] [IsDedekindDomain R] [Infinite R] [Ring.HasFiniteQuotients R]
variable {S : Finset ℕ} {I : ℕ → Ideal R} {J : Ideal R} [Fintype (R ⧸ J)]
variable (T : Chart S I) (r : ℕ → R) (h : ∀ i ∈ S, J ≤ I i) (b : R ⧸ J)

/-- The proportion missed in a common quotient. -/
def escape (S : Finset ℕ) (I : ℕ → Ideal R) (r : ℕ → R) (b : R ⧸ J) :=
  ∀ i ∈ S, rep b - r i ∉ I i

namespace Chart
def model (T : Chart S I) (r : ℕ → R) (h : ∀ i ∈ S, J ≤ I i) (b : R ⧸ J) : Fractional.System where
  m := T.m
  n := T.n
  S := S
  d := T.d
  last := T.last
  Q := fun p => absNorm (T.P p)
  D := fun _ => draw (R ⧸ J)
  a := fun i p n => rep (decode (R ⧸ J) n) + rep b - r i ∈ T.P p ^ T.d i p
  arity := fun _ hp => prime_size (T.prime _ hp)
  normalized := fun _ _ => draw_one
  depth := T.depth
  assigned := T.assigned
  measure := fun _ hi _ hp => (local_prob (T.prime _ hp) _
    ((h _ hi).trans (T.part hi hp)) b _).le
  later := by
    intro i hi p hp
    exact ⟨T.later i hi p hp,fun _ => by simp [T.later i hi p hp]⟩

theorem bound {C : ℝ} (up : upper R C) : (T.model r h b).Mertens C := by
  intro p hp
  change p < T.m at hp
  have sub : range (p+1) ⊆ range T.m := range_mono hp
  have val := up (absNorm (T.P p)) (prime_size (T.prime _ hp)) ((range (p+1)).image T.P)
    (by
      intro P hP
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hP
      exact ⟨T.prime j (mem_range.mp (sub hj)),T.sorted j p
        (Nat.le_of_lt_succ (mem_range.mp hj)) hp⟩)
  rw [sum_image (T.inj.mono (show (↑(range (p+1)) : Set ℕ) ⊆ ↑(range T.m) from sub))] at val
  exact val

theorem mult {s : ℕ} (cp : copies S I s) : (T.model r h b).mult s := by
  intro G sub same
  refine cp G sub fun i hi j hj => ?_
  rw [T.factor _ (sub hi),T.factor _ (sub hj)]
  exact prod_congr rfl fun p hp => congrArg _ (same _ hi _ hj p hp)

theorem size {i : ℕ} (hi : i ∈ S) : (T.model r h b).norm i = absNorm (I i) := by
  rw [T.factor i hi,map_prod]
  simp_rw [map_pow]
  rfl

#print axioms bound
end Chart
end
end Protected.IdealBound
