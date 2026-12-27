import DefectGrid

namespace Defect
open Finset Real Filter
open scoped Classical
noncomputable section

/-- Fraction a/(a+b) in lowest terms between zero and one. -/
def Valid (a b : ℕ) := 0 < a ∧ 0 < b ∧ Nat.Coprime a b
def point (a b : ℕ) := (a:ℚ)/((a+b:ℕ):ℚ)
def height (a b : ℕ) := log (a+b:ℕ)
def support (a b : ℕ) := a.primeFactors ∪ b.primeFactors ∪ (a+b).primeFactors
def weight (S : Finset ℕ) := ∑ p ∈ S, log p
def radicalLog (n : ℕ) := weight n.primeFactors

/-- External input, the rational product-of-lines specialization of the
truncated height inequality with zero additive constant. -/
def HeightInput : Prop :=
  ∀ k : ℕ, 0 < k → ∀ ε : ℝ, 0 < ε →
    ∃ P : MvPolynomial (Fin k) ℚ, P ≠ 0 ∧
      ∀ a b : Fin k → ℕ, (∀ i, Valid (a i) (b i)) →
        MvPolynomial.eval (fun i => point (a i) (b i)) P ≠ 0 →
        (1-ε) * ∑ i, height (a i) (b i) ≤
          weight (univ.biUnion (fun i => support (a i) (b i)))

lemma weight_ge (S : Finset ℕ) : 0 ≤ weight S :=
  sum_nonneg fun _ _ => log_natCast_nonneg _

lemma weight_le {S T : Finset ℕ} (h : S ⊆ T) : weight S ≤ weight T :=
  sum_le_sum_of_subset_of_nonneg h fun _ _ _ => log_natCast_nonneg _

lemma weight_union (S T : Finset ℕ) : weight (S ∪ T) ≤ weight S + weight T := by
  have u : weight (S ∪ T)+weight (S ∩ T) = weight S + weight T :=
    sum_union_inter
  linarith [weight_ge (S ∩ T)]

lemma weight_all {ι : Type} (I : Finset ι) (f : ι → Finset ℕ) :
    weight (I.biUnion f) ≤ ∑ i ∈ I, weight (f i) := by
  induction I using Finset.induction_on with
  | empty => simp [weight]
  | @insert i I h ih =>
    rw [biUnion_insert, sum_insert h]
    exact (weight_union ..).trans (add_le_add le_rfl ih)

lemma outside {ι : Type} (I : Finset ι) (f : ι → Finset ℕ) (S : Finset ℕ) :
    weight (I.biUnion f) ≤ weight S + ∑ i ∈ I, weight (f i \ S) := by
  have sub : I.biUnion f ⊆ S ∪ I.biUnion (fun i => f i \ S) := by
    intro p hp
    obtain ⟨i,hi,w⟩ := mem_biUnion.mp hp
    by_cases t : p ∈ S
    · exact mem_union.mpr (Or.inl t)
    exact mem_union.mpr (Or.inr (mem_biUnion.mpr ⟨i,hi,mem_sdiff.mpr ⟨w,t⟩⟩))
  exact (weight_le sub).trans ((weight_union ..).trans (add_le_add le_rfl (weight_all ..)))

#print axioms outside
end
end Defect
