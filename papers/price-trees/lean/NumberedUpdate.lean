import Chronology
import Rigidity.ExchSubBoxes

/-! Equality, not an approximation. At each occupied slot the numbered
Bellman update equals a word insertion under the sign change. -/
namespace Ties.Link
open Finset Real Rigidity
open scoped Classical
noncomputable section
variable {k : ℕ} {L : SplitRows k} {W : Rigidity.Slot k → Word}
  {p : Word → ℝ} {i v : Rigidity.Slot k}

lemma load_formula (h : Labeling L W) (p : Word → ℝ) (v) :
    exchL L (fun j => p (W j)) v = bonus p (W v) := h.bonus _ _

lemma suffix_cost (h : Labeling L W) (e : earlier (W i) (W v))
    (C : State) {c : ℕ} (u : c ≤ 1) :
    exchCost (fee W C) (exchAnc L v) (i.val+c) k =
      -(part C (W v) ((W i).length+c) (W v).length).1 := by
  apply h.sum (a:=i.val+c)
  · intro j
    simp only [exchSeg_mem,exchAnc_mem,h.before,exchSlot,and_true]
  exact fun _ y => h.offset e y u

lemma suffix_update (h : Labeling L W) (e : earlier (W i) (W v))
    (p : Word → ℝ) (C : State) {c : ℕ} (u : c ≤ 1) :
    exchG (p (W v)) (exchL L (fun j => p (W j)) v)
        (exchCost (fee W C) (exchAnc L v) (i.val+c) k) =
      2*log 2*p (W v) - (evalPath p 0 C (W v) ((W i).length+c)).1 := by
  rw [load_formula h,suffix_cost h e C u]
  exact transfer_soft _ _ _

theorem numbered_update (h : Labeling L W) (p : Word → ℝ) (C : State) (v) :
    exchUpdate L (fun i => p (W i)) v (fee W C) = fee W (addSplit p 0 C (W v)) := by
  funext i
  rw [exchUpdate,exchRun,exchNext]
  by_cases m : i ∈ exchAnc L v
  · have e := (h.before i v).mp (exchAnc_mem.mp m)
    have initial := suffix_update h e p C (c:=0) (by decide)
    simp only [Nat.add_zero] at initial
    rw [ite_eq_left m,initial,
      suffix_update h e p C (c:=1) le_rfl,fee,at_ancestor _ _ _ e,Prod.fst_sub]
    ring
  rw [ite_eq_right m]
  rcases eq_or_ne i v with rfl|ne
  · rw [ite_eq_left rfl,fee,at_birth,load_formula h]
    simp only [pushSoft,Prod.fst_sub,leaf,children,exchG,pressD,soft,sub_zero]
    ring
  have x : ¬ W i <+: W v := fun y => m
    (exchAnc_mem.mpr ((h.before _ _).mpr (earlier_iff.mpr ⟨y,h.inj.ne ne⟩)))
  rw [ite_eq_right ne,fee,fee,away _ _ _ x]

#print axioms Ties.Link.numbered_update
end
end Ties.Link
