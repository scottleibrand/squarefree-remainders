import Rigidity.SharpLoad
import Rigidity.SharpBetaInputs
import Rigidity.BottomPrices

/-! Simultaneous moves in the two-unary-edge case of sharp.tex. Keep
the original slot labels and replace the contribution of w alone. -/
namespace Rigidity
open Finset Real
open scoped Classical
noncomputable section
variable {k : ℕ} {L : SplitRows k} {w v u i : Slot k}

def sharpSole (L : SplitRows k) (v w : Slot k) :=
  directSplit L v w ∧ ∀ i, directSplit L v i → i = w

def sharpMove (L : SplitRows k) (w v u : Slot k) :=
  splitBottom L w univ ∧ sharpSole L v w ∧ sharpSole L u v

def sharpAdjusted (L : SplitRows k) (p : Prices k) : Prices k := fun w =>
  if h : ∃ v u, sharpMove L w v u then sharpU * p h.choose_spec.choose else p w

theorem sharpMove.unique {v' u' : Slot k} (h : sharpMove L w v u) (h' : sharpMove L w v' u') :
    v = v' ∧ u = u' := by
  have e := h.2.1.1.unique h'.2.1.1
  subst v'
  exact ⟨rfl,h.2.2.1.unique h'.2.2.1⟩

theorem sharpAdjusted_move (p : Prices k) (h : sharpMove L w v u) :
    sharpAdjusted L p w = sharpU * p u := by
  have e : ∃ v' u', sharpMove L w v' u' := ⟨v,u,h⟩
  rw [sharpAdjusted,dite_eq_left e,(e.choose_spec.choose_spec.unique h).2]

theorem sharpAdjusted_retain (p : Prices k) (hn : ¬ ∃ v u, sharpMove L w v u) :
    sharpAdjusted L p w = p w := by
  rw [sharpAdjusted,dite_eq_right hn]

theorem sharpMove_kept (h : splitAncestor L i w) : ¬ ∃ v u, sharpMove L i v u := by
  rintro ⟨v,u,hm⟩
  exact ancestor_not_bottom h (mem_bottomSet.mpr hm.1)

theorem sharpMove_floor : 7/5 ≤ sharpU := by
  have hp : 0 < log (2/(exp 1-1)) := by linarith [precise_q.1]
  rw [sharpU,le_div_iff₀ hp]
  linarith [precise_q.2,log_two_gt_d9]

end
end Rigidity
