import Rigidity.Entropy
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.NormNum

/-! Weighted entropy surplus for subspace tests. The common quotient
is retained when two groups of linear forms are joined. -/
namespace Rigidity
open Finset Module
open scoped Classical

variable {Ω E : Type*} [Fintype Ω] [AddCommGroup E] [Module ℚ E]
  [FiniteDimensional ℚ E]
variable (p : Ω → ℝ) (X : Ω → E)

def sameCoset (U : Submodule ℚ E) (i j : Ω) := X i - X j ∈ U

omit [Fintype Ω] [FiniteDimensional ℚ E] in
theorem cosetEquiv (U : Submodule ℚ E) : Equivalence (sameCoset X U) := by
  constructor
  · intro i
    simp [sameCoset]
  · intro i j hij
    unfold sameCoset at *
    simpa using U.neg_mem hij
  · intro i j k h g
    unfold sameCoset at *
    simpa using U.add_mem h g

noncomputable def quotH (U : Submodule ℚ E) :=
  partitionEntropy p (sameCoset X U)

noncomputable def surplus (U : Submodule ℚ E) :=
  quotH p X U - ((finrank ℚ E : ℝ) - finrank ℚ U)

noncomputable def commonMI (U V : Submodule ℚ E) :=
  quotH p X U + quotH p X V - quotH p X (U ⊔ V) - quotH p X (U ⊓ V)

omit [FiniteDimensional ℚ E] in
/-- Conditional mutual information given the common linear quotient
is nonnegative, even when the two families are linearly dependent. -/
theorem commonMInonneg (hp : ∀ i, 0 < p i) (U V : Submodule ℚ E) :
    0 ≤ commonMI p X U V := by
  have h := entropyConditioning p (sameCoset X U) (sameCoset X (U ⊔ V))
    (sameCoset X V) hp (cosetEquiv X U) (cosetEquiv X _) (cosetEquiv X V)
    (fun _ _ h => Submodule.mem_sup_right h)
  have eq : joint (sameCoset X U) (sameCoset X (U ⊔ V)) = sameCoset X U := by
    ext i j
    exact ⟨fun a => a.1, fun a => ⟨a, Submodule.mem_sup_left a⟩⟩
  rw [eq] at h
  change quotH p X (U ⊓ V) - quotH p X V ≤
    quotH p X U - quotH p X (U ⊔ V) at h
  unfold commonMI
  linarith

/-- Exact accounting for a single stage, including the rank term. -/
theorem splitSurplus (U V : Submodule ℚ E) :
    surplus p X (U ⊓ V) =
      surplus p X U + surplus p X V - surplus p X (U ⊔ V) - commonMI p X U V := by
  have h := congrArg (fun n : ℕ => (n : ℝ)) (Submodule.finrank_sup_add_finrank_inf_eq U V)
  simp only [Nat.cast_add] at h
  unfold surplus commonMI
  linarith

/-- Fresh quotients at a tree split cannot be combinations of
strictly lower differences, as the activating bit witnesses. -/
theorem separatorIsNew (U : Submodule ℚ (E →ₗ[ℚ] ℚ)) (f : E →ₗ[ℚ] ℚ)
    (x : E) (hx : f x ≠ 0) (hu : ∀ g ∈ U, g x = 0) :
    finrank ℚ (U ⊔ Submodule.span ℚ {f} : Submodule ℚ (E →ₗ[ℚ] ℚ)) =
      finrank ℚ U + 1 :=
  Submodule.finrank_sup_span_singleton (fun h => hx (hu f h))

/-- Integrated inequality with changing state spaces. Only the
total common surplus is assumed nonnegative. -/
theorem integratedSplit {I : Type*} [Fintype I] (w : I → ℝ)
    (A : I → Type*) (V : I → Type*) [∀ i, Fintype (A i)]
    [∀ i, AddCommGroup (V i)] [∀ i, Module ℚ (V i)]
    [∀ i, FiniteDimensional ℚ (V i)]
    (π : ∀ i, A i → ℝ) (f : ∀ i, A i → V i) (U W : ∀ i, Submodule ℚ (V i))
    (hw : 0 ≤ ∑ i, w i * surplus (π i) (f i) (U i ⊔ W i)) :
    (∑ i, w i * surplus (π i) (f i) (U i ⊓ W i)) +
    (∑ i, w i * commonMI (π i) (f i) (U i) (W i)) ≤
    (∑ i, w i * surplus (π i) (f i) (U i)) +
    (∑ i, w i * surplus (π i) (f i) (W i)) := by
  simp_rw [splitSurplus, mul_sub, mul_add, sum_sub_distrib, sum_add_distrib]
  linarith

end Rigidity
