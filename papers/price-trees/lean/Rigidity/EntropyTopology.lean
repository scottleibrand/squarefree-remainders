import Rigidity.ComparisonInputs
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

namespace Rigidity
open Finset Real
open scoped Classical
noncomputable section

theorem partitionEntropy_continuous {X : Type} [Fintype X]
    {R : X → X → Prop} (h : Equivalence R) :
    Continuous (fun q : X → ℝ => partitionEntropy q R) := by
  let f (x : X) := {y | R x y}
  have eq : (fun x y => f x = f y) = R := by
    funext x y
    apply propext
    constructor
    · intro e
      have hy : y ∈ f x := e.symm ▸ (show y ∈ f y from h.refl _)
      exact hy
    · intro e
      ext z
      exact ⟨fun d => h.trans (h.symm e) d,fun d => h.trans e d⟩
  have ep (q : X → ℝ) : partitionEntropy q R =
      -∑ a, finitePush f q a * log (finitePush f q a) := by
    have e := partitionEntropy_push f q Eq
    rw [eq] at e
    rw [← e]
    unfold partitionEntropy blockMass
    congr 1
    apply sum_congr rfl
    intro a ha
    rw [sum_eq_single_of_mem a ha]
    · simp
    · intro y _ h; simp [Ne.symm h]
  simp_rw [ep]
  apply Continuous.neg
  apply continuous_finsetSum
  intro i _
  exact Real.continuous_mul_log.comp (show Continuous fun q => finitePush f q i by
    unfold finitePush; fun_prop)

theorem coset_equiv {k : ℕ} (W : RowSpace k) :
    Equivalence (fun x y => liftBits x - liftBits y ∈ W) where
  refl x := by simp
  symm := fun h => by simpa using W.neg_mem h
  trans := fun h h' => by simpa using W.add_mem h h'

end
end Rigidity
