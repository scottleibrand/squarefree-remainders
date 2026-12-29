import Rigidity.SliceProof

/-! A baseline subset indexes slots. Reassign its labels injectively
within each cell. No labels in a cell are placed in sorted order. -/
namespace Rigidity
open Finset
open scoped Classical
noncomputable section

abbrev Positions (S B : Finset ℕ) (c : ℕ → ℕ) :=
  {a : ↥B → ↥S // Function.Injective a ∧ ∀ i, c (a i).val = c i.val}

variable {S B : Finset ℕ} {c : ℕ → ℕ}

def placed (a : Positions S B c) : Finset ℕ :=
  univ.image (fun i => (a.val i).val)

theorem placed_subset (a : Positions S B c) : placed a ⊆ S :=
  image_subset_iff.mpr fun i _ => (a.val i).property

def positionMass (S B : Finset ℕ) (c : ℕ → ℕ) : ℝ :=
  ∑ a : Positions S B c, atomWeight S (placed a)

def positionWeight (a : Positions S B c) := atomWeight S (placed a) / positionMass S B c

def labelEquiv (a : Positions S B c) : ↥B ≃ ↥(placed a) :=
  Equiv.ofBijective (fun i => ⟨(a.val i).val, mem_image_of_mem _ (mem_univ i)⟩)
    ⟨fun _ _ he => a.property.1 (Subtype.ext (congrArg (fun z : ↥(placed a) => z.val) he)), by
      intro n
      obtain ⟨i,_,hi⟩ := mem_image.mp n.property
      exact ⟨i,Subtype.ext hi⟩⟩

def markChart {k : ℕ} (a : Positions S B c) : GridMarks k B ≃ GridMarks k (placed a) :=
  Equiv.arrowCongr (labelEquiv a) (Equiv.refl _)

def markDiff {k : ℕ} (L : SplitRows k) (x y : GridMarks k B) (p : ↥B) (i : Fin (k-1)) : ℚ :=
  (liftBits (y p) (L.right i) - liftBits (y p) (L.left i)) -
  (liftBits (x p) (L.right i) - liftBits (x p) (L.left i))

end
end Rigidity
