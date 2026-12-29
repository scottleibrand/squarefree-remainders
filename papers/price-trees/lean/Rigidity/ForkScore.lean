import Rigidity.ForkProduct

namespace Rigidity
open Finset
open scoped Classical
noncomputable section
variable {k : ℕ}

open Real
variable {L : SplitRows k} {p : Prices k} {C : PressCuts p} {a b : BitColumn k → ℝ}

theorem fork_score (C : PressCuts p) (hp : p ∈ conePrices L) (i : Slot k)
    (a : BitColumn k → ℝ) :
    C.score L (pressBranch L i) a = C.score L (pressDesc L i) a + p i *
      (partitionEntropy a (pressLetters L (pressBranch L i)) -
        partitionEntropy a (pressLetters L (pressDesc L i))) := by
  have h := fun j => pressDelta_weighted L ⊤ a i C hp j
  have ht := fun S => pressEntropy_letters L (V := ⊤) (μ := a) S (fun _ _ => Submodule.mem_top)
  simp only [pressDelta,pressIncrement,ht] at h
  rw [add_comm,← sub_eq_iff_eq_add]
  simp only [PressCuts.score,pressBranch,← sum_sub_distrib,← mul_sub,h,← sum_mul,C.recover]

theorem fork_score_sub (C : PressCuts p) (L : SplitRows k) (i : Slot k)
    (ha : a ∈ probVectors _) :
    C.score L (pressDesc L i) a ≤ C.score L (pressChild L i false) a +
      C.score L (pressChild L i true) a := by
  simp only [PressCuts.score,← sum_add_distrib,← mul_add]
  refine sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (C.pos j)
  let R := pressLetters L (C.mask j ∩ pressChild L i false)
  let S := pressLetters L (C.mask j ∩ pressChild L i true)
  let T := fun _ _ : BitColumn k => True
  have h := conditioning_nonnegative_law a ha.1 R T S (sees_equiv ..)
    ⟨fun _ => trivial,fun _ => trivial, fun _ _ => trivial⟩ (sees_equiv ..)
    (fun _ _ _ => trivial)
  have e : joint R S = pressLetters L (C.mask j ∩ pressDesc L i) := by
    funext x y; simp only [joint,R,S,pressLetters,pressDesc,mem_inter,mem_union]; grind
  rw [e,show joint R T = R by ext; simp [joint,T],pressEntropy_const _ ha.2
    (A := T) (fun _ _ _ _ => trivial),sub_zero, sub_le_iff_le_add] at h
  exact h

theorem splice_score (C : PressCuts p) (L : SplitRows k) (i : Slot k)
    (ha : a ∈ probVectors _) (hb : b ∈ probVectors _) :
    C.score L (pressDesc L i) (spliceLaw L i a b) =
      C.score L (pressChild L i false) a + C.score L (pressChild L i true) b := by
  simp only [PressCuts.score,← sum_add_distrib,← mul_add]
  refine sum_congr rfl fun j _ => ?_
  have e (d) : pressChild L i d ⊆ pressDesc L i := fun _ hj =>
    (pressDesc_iff ..).mpr ((pressChild_mem ..).mp hj).1
  rw [splice_entropy ha hb _ inter_subset_right,inter_assoc,inter_assoc,
    inter_eq_right.mpr (e false),inter_eq_right.mpr (e true)]

theorem splice_status (L : SplitRows k) (i : Slot k)
    (ha : a ∈ probVectors _) (hb : b ∈ probVectors _) :
    pressZero L (pressChild L i false) (spliceLaw L i a b) = pressZero L (pressChild L i false) a ∧
    pressZero L (pressChild L i true) (spliceLaw L i a b) = pressZero L (pressChild L i true) b ∧
    pressZero L (pressDesc L i) (spliceLaw L i a b) =
      pressZero L (pressChild L i false) a * pressZero L (pressChild L i true) b := by
  have e (d) : pressChild L i d ⊆ pressDesc L i := fun _ hj =>
    (pressDesc_iff ..).mpr ((pressChild_mem ..).mp hj).1
  have he {q : BitColumn k → ℝ} (h : q ∈ probVectors _) : pressZero L ∅ q = 1 := by
    simp [pressZero,blockMass,pressLetters,h.2]
  have hd := pressDisjoint L i
  rw [splice_zero a b _ (e false),splice_zero a b _ (e true),splice_zero a b _ Subset.rfl,
    inter_self,inter_self,disjoint_iff_inter_eq_empty.mp hd,disjoint_iff_inter_eq_empty.mp hd.symm,
    he ha,he hb,mul_one,one_mul,inter_eq_right.mpr (e false),inter_eq_right.mpr (e true)]
  exact ⟨rfl,rfl,rfl⟩

end
end Rigidity
