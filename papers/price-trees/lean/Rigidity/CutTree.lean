import Rigidity.Branches
import Rigidity.FGK

/-! The eight edge ratios of branching.tex §1 and the cutoff rule in §3.
The root has suffix 01 and time 1/2. The six-letter context can be fixed
to 000001 when assigning block laws. -/
namespace Rigidity
noncomputable section

abbrev Suffix := Bool × Bool

def edge (a : Suffix) (b : Bool) : ℝ :=
  (match a, b with
  | (false,false), false => 170092635
  | (false,false), true  => 116348953
  | (false,true),  false => 174419120
  | (false,true),  true  => 115952235
  | (true,false),  false => 169395488
  | (true,false),  true  => 116716298
  | (true,true),   false => 173902029
  | (true,true),   true  => 116317810) / 1000000000

def leafCount : BinaryTree → ℕ
  | .leaf => 1
  | .fork l r => leafCount l + leafCount r

def cutoff (B : ℝ) : BinaryTree → Suffix → ℝ → Prop
  | .leaf, _, t => t < B
  | .fork l r, a, t => B ≤ t ∧
      cutoff B l (a.2,false) (t * edge a false) ∧
      cutoff B r (a.2,true) (t * edge a true)

def rootCut (B : ℝ) (T : BinaryTree) : Prop :=
  0 < B ∧ B ≤ 1/2 ∧ cutoff B T (false,true) (1/2)

def freezeRatio : ℝ := 1751/20000

/-- A fixed finite-tree input. No uniformity in B, T or k is required. -/
def cutRealization : Prop :=
  ∀ (B : ℝ) (T : BinaryTree), rootCut B T → treeGood (leafCount T) (freezeRatio * B)

end
end Rigidity
