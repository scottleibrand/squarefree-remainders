import Mathlib.Combinatorics.Additive.PluenneckeRuzsa
import Mathlib.Combinatorics.Additive.RuzsaCovering
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring

/-! Basic conventions for counting in a finite abelian group.
All normalizations are real, so division entails no rounding. -/
namespace Spread
open Finset
open scoped Classical Pointwise
noncomputable section
variable {G : Type*}

def size (S : Finset G) := (S.card:ℝ)

@[simp] theorem size_nonneg (S : Finset G) : 0 ≤ size S := Nat.cast_nonneg _
@[simp] theorem size_pos {S : Finset G} : 0 < size S ↔ S.Nonempty := by
  simp [size,card_pos]
theorem size_mono {S T : Finset G} (h : S ⊆ T) : size S ≤ size T :=
  Nat.cast_le.mpr (card_le_card h)
theorem sum_size (S : Finset G) : ∑ _ ∈ S, (1:ℝ) = size S := by
  simp [size]
theorem sum_scale (S : Finset G) (c : ℝ) : ∑ _ ∈ S, c = size S * c := by
  simp [size]
theorem size_image_le {T : Type*} (f : G → T) (S : Finset G) :
    size (S.image f) ≤ size S := Nat.cast_le.mpr card_image_le
theorem size_image {T : Type*} {f : G → T} {S : Finset G}
    (h : Set.InjOn f S) : size (S.image f) = size S := by
  rw [size,card_image_of_injOn h,size]
theorem size_prod {T : Type*} (S : Finset G) (U : Finset T) :
    size (S ×ˢ U) = size S * size U := by simp [size]
theorem size_sub [AddCommGroup G] (S T : Finset G) : size (S - T) ≤ size S * size T := by
  unfold size
  exact_mod_cast (card_sub_le (s:=S) (t:=T))
theorem size_add [AddCommGroup G] (S T : Finset G) : size (S + T) ≤ size S * size T := by
  unfold size
  exact_mod_cast (card_add_le (s:=S) (t:=T))
end
end Spread
