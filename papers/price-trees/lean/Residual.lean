import LocalCost
import Insertion

/-! Construct the local cost object used in the chain count from
individual path insertion comparisons for nested tests. -/

namespace Ties
open Real Finset
noncomputable section
variable {X : Type} [DecidableEq X]

lemma drop_nonneg (l : List Update) {a b : ℝ} (h : a ≤ b) : 0 ≤ drop l a b := by
  have hm : MonotoneOn (finish l) (Set.Icc a b) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b)
      (fun z _ => (pressure_deriv l z).continuousAt.continuousWithinAt)
      (fun z _ => (pressure_deriv l z).hasDerivWithinAt)
      (fun _ _ => (exp_pos _).le)
  exact sub_nonneg.mpr (hm (Set.left_mem_Icc.mpr h) (Set.right_mem_Icc.mpr h) h)

structure LocalRun (X : Type) [DecidableEq X] where
  valid : Finset X → Prop
  arrive : ℝ
  free : ℝ
  bounded : arrive ≤ free
  run : Finset X → List Update
  grow : ∀ s t, valid s → valid t → s.Nonempty → s ⊂ t →
    ∃ u, valid u ∧ s ⊂ u ∧ u ⊆ t ∧
      ∀ z ∈ Set.Icc arrive free, InsertAt (run s) (run u) z

namespace LocalRun

variable (R : LocalRun X)

def size (s : Finset X) := drop (R.run s) R.arrive R.free

theorem nn (s : Finset X) : 0 ≤ R.size s := drop_nonneg _ R.bounded

theorem shrink (s t : Finset X) (hs : R.valid s) (ht : R.valid t)
    (hne : s.Nonempty) (h : s ⊂ t) : R.size t ≤ 2/5 * R.size s := by
  obtain ⟨u,hu,su,ut,i⟩ := R.grow s t hs ht hne h
  have hstep : R.size u ≤ 2/5 * R.size s := insertion_shrink R.bounded i
  by_cases e : u = t
  · exact e ▸ hstep
  have H : u ⊂ t := ⟨ut,fun rev => e (Subset.antisymm ut rev)⟩
  have c := shrink u t hu ht (hne.mono su.1) H
  linarith [R.nn u]
termination_by t.card - s.card
decreasing_by
  have h₁ := card_lt_card su
  have h₂ := card_lt_card H
  omega

def residual : Residual X where
  valid := R.valid
  d := R.size
  nn := fun s _ => R.nn s
  shrink := R.shrink

end LocalRun
#print axioms LocalRun.shrink
end
end Ties
