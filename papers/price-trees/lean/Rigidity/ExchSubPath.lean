import Rigidity.ExchSubRatio

/-! Path geometry. Two ancestor paths meet in an initial segment of each.
For three paths this removes dependence on at least one marked vertex
from the update multiplier at the end of their common segment. -/
namespace Rigidity
open Finset Real
open scoped Classical
noncomputable section
variable {k : ℕ} {L : SplitRows k} {p : Prices k} {A B : SplitSet k}
  {τ : Equiv.Perm (Slot k)} {μ : BitColumn k → ℝ} {v w : Slot k}
variable {c d e f : Prices k} {P Q U : SplitSet k} {a b t i j : ℕ} {r s l : ℝ}

def exchAnc (L : SplitRows k) (v : Slot k) : SplitSet k :=
  univ.filter (fun i => splitAncestor L i v)

@[simp] theorem exchAnc_mem {u : Slot k} : u ∈ exchAnc L v ↔ splitAncestor L u v := by
  simp [exchAnc]

@[simp] theorem exchAnc_irrefl : v ∉ exchAnc L v :=
  fun h => lt_irrefl _ (exchAnc_mem.mp h).1

def exchChain (L : SplitRows k) (P : SplitSet k) : Prop :=
  lowerIdeal L P ∧ ∀ i ∈ P, ∀ j ∈ P, i < j → splitAncestor L i j

theorem exchAnc_chain : exchChain L (exchAnc L v) := by
  simp only [exchChain,lowerIdeal,exchAnc_mem]
  exact ⟨fun _ _ h g => (h.trans_child g).1,fun _ hu _ hw h =>
    ⟨h,fun _ hi => (hu.2 _ hi).trans (hw.2 _ (hi.trans h)).symm⟩⟩

theorem exchChain.inter (h : exchChain L P) (g : exchChain L Q) :
    exchChain L (P ∩ Q) := by
  simp only [exchChain,lowerIdeal,mem_inter]
  exact ⟨fun _ _ hij hj => ⟨h.1 _ _ hij hj.1,g.1 _ _ hij hj.2⟩,
    fun _ hi _ hj => h.2 _ hi.1 _ hj.1⟩

theorem exchChain.meet (h : exchChain L P) (g : exchChain L Q) :
    ∃ t, exchMeet P Q t := by
  by_cases he : (P ∩ Q).Nonempty
  · obtain ⟨i,hi,hm⟩ := (P ∩ Q).exists_max_image (fun i => i.val) he
    obtain ⟨hp,hq⟩ := mem_inter.mp hi
    refine ⟨i.val+1,exchSlot i,?_,fun j hj hj' => Nat.lt_succ_of_le (hm _ (mem_inter.mpr ⟨hj,hj'⟩))⟩
    intro j hj
    rcases (Nat.le_of_lt_succ hj).eq_or_lt with e|e
    · rw [Fin.ext e]; exact iff_of_true hp hq
    exact ⟨fun hj => g.1 _ _ (h.2 _ hj _ hp e) hq,fun hj => h.1 _ _ (g.2 _ hj _ hq e) hp⟩
  exact ⟨0,Nat.zero_le _,fun _ hi => (Nat.not_lt_zero _ hi).elim,
    fun i hi hi' => (he ⟨i,mem_inter.mpr ⟨hi,hi'⟩⟩).elim⟩

theorem exchChain.fork (h : exchChain L U) (hp : lowerIdeal L P) (hq : lowerIdeal L Q) :
    P ∩ U ⊆ P ∩ Q ∨ Q ∩ U ⊆ P ∩ Q := by
  by_contra! hl
  obtain ⟨i,hi,hi'⟩ := not_subset.mp hl.1
  obtain ⟨j,hj,hj'⟩ := not_subset.mp hl.2
  obtain ⟨hip,hiu⟩ := mem_inter.mp hi
  obtain ⟨hjq,hju⟩ := mem_inter.mp hj
  rcases lt_trichotomy i j with e|e|e
  · exact hi' (mem_inter.mpr ⟨hip,hq _ _ (h.2 _ hiu _ hju e) hjq⟩)
  · exact hi' (mem_inter.mpr ⟨hip,e.symm ▸ hjq⟩)
  exact hj' (mem_inter.mpr ⟨hp _ _ (h.2 _ hju _ hiu e) hip,hjq⟩)

theorem exchChain.shallow (h : exchChain L P) (hq : lowerIdeal L Q)
    (hu : lowerIdeal L U) (hn : ¬ P ∩ Q ⊆ U) : P ∩ U ⊆ P ∩ Q :=
  by
    have h' := (h.fork hq hu).resolve_left (fun e => hn (fun _ hi => (mem_inter.mp (e (mem_inter.mpr (mem_inter.mp hi).symm))).2))
    intro i hi
    have g := h' (mem_inter.mpr ⟨(mem_inter.mp hi).2,(mem_inter.mp hi).1⟩)
    exact mem_inter.mpr ⟨(mem_inter.mp hi).1,(mem_inter.mp g).1⟩

theorem exchMeet.truncate (hm : exchMeet P Q t) (hs : P ⊆ Q) :
    exchD r c P a b = exchD r c Q a (min b t) := by
  have eq : exchSeg P a b = exchSeg Q a (min b t) := by
    ext i
    simp only [exchSeg_mem,lt_min_iff]
    exact ⟨fun h => ⟨hs h.1,h.2.1,h.2.2,hm.2.2 _ h.1 (hs h.1)⟩,
      fun h => ⟨(hm.2.1 _ h.2.2.2).mpr h.1,h.2.1,h.2.2.1⟩⟩
  rw [exchD,exchD,exchCost,exchCost,eq]

theorem exchRatio.restrict (h : exchRatio r Q c d) (hc : exchChain L Q) (hp : exchChain L P)
    (hs : P ⊆ Q) : exchRatio r P c d := by
  obtain ⟨t,hm⟩ := hp.meet hc
  constructor
  · intro a b
    rw [hm.truncate hs,hm.truncate hs]
    exact h.1 _ _
  · intro a i b hai _
    simp only [hm.truncate hs]
    rcases le_total i (min b t) with e|e
    · exact h.2 _ _ _ hai e
    simp only [exchD_empty e,zero_mul,mul_zero,le_refl]

theorem exchMeet.cover (hm : exchMeet P Q t) (hs : P ⊆ Q) (hr : 0 < r) :
    exchD r (exchNext r l v Q c) P a k = exchR r l Q c t * exchD r c P a k := by
  rw [hm.truncate hs,hm.truncate hs,min_eq_right hm.1]
  exact exchD_step hr ⟨le_rfl,fun _ _ => Iff.rfl,fun i _ _ => exchSlot i⟩ hm.1

theorem exchMeet.indep {R : SplitSet k} (hm : exchMeet U Q t) (hs : R ∩ Q ⊆ U)
    (he : ∀ i ∈ Q, i ∉ R → d i = c i) :
    exchR r l Q d t = exchR r l Q c t := by
  have eq : exchCost d Q t k = exchCost c Q t k := by
    apply exchCost_congr (fun _ _ _ => Iff.rfl)
    intro i hi hai _
    exact he i hi fun h => (hm.2.2 _ (hs (mem_inter.mpr ⟨h,hi⟩)) hi).not_ge hai
  rw [exchR,exchR,eq]

end
end Rigidity
