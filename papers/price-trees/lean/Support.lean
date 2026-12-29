import Directions

/-! Restriction of a row to a branch has value at most the pressure
there at the comparison prices. No entropy maximizer is needed. -/
namespace Ties
open Finset
noncomputable section
variable {p q : Word → ℝ} {r j : Word} {S : Finset Word} {l : List Word} {R : ℝ}

namespace OnBranch
variable (e : OnBranch r q)
include e

lemma no_bonus (a : ¬r <+: j) : bonus q j = 0 := by
  have g : ¬r <+: j.dropLast := fun h => a (h.trans (List.dropLast_prefix _))
  simp [bonus,e.2 _ g]

lemma no_state (l : List Word) (a : ¬r <+: j) : sweep q 0 0 l j = 0 := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l b ih =>
    rw [sweep_append,sweep_cons,sweep_nil]
    by_cases eq : j = b
    · subst b
      rw [at_birth]
      ext <;> simp [pushSoft,leaf,children,soft,response,e.2 j a,bonus]
    exact zero_stays _ _ ih eq

lemma no_input (l : List Word) (a : ¬r <+: j) (k : ℕ) :
    (pathInput q 0 (sweep q 0 0 l) j k).1 = 0 := by
  have z : part (sweep q 0 0 l) j k j.length = 0 := by
    apply sum_eq_zero
    intro x _
    exact e.no_state _ (fun g => a (g.trans (List.take_prefix _ _)))
  rw [pathInput,z,add_zero]
  exact e.no_bonus a

lemma no_penalty (p C) (l : List Word) (a : ¬r <+: j) (k : ℕ) :
    penaltyAt p q C (sweep q 0 0 l) j k = 0 := by
  simp [penaltyAt,loss,soft,response,e.2 j a,e.no_input l a]

theorem restrict (l : List Word) :
    (surplus q 0 l).1 = (surplus q 0 (branch r l)).1 := by
  rw [←sub_eq_zero,←Prod.fst_sub,surplus_diff,Prod.fst_sum]
  refine sum_eq_zero ?_
  intro i hi
  have g : ¬ r <+: i := fun h =>
    (mem_sdiff.mp hi).2 (mem_cut.mpr ⟨(mem_sdiff.mp hi).1,h⟩)
  rw [e.no_state l g,add_zero]
  change 2*Real.log 2*q i - bonus q i - q i = 0
  rw [e.2 _ g,e.no_bonus g]; ring

lemma accurate (H : Growth p) (s : Ancestral S) (a : ∀ i ∈ l, i ∈ S) (nd : l.Nodup) :
    ∃ R, Accuracy S (sweep p q 0 l) (sweep q 0 0 l) R := by
  induction l using List.reverseRecOn with
  | nil => exact ⟨0,Accuracy.zero _⟩
  | append_singleton l j ih =>
    obtain ⟨R,hr⟩ := ih (fun i g => a _ (List.mem_append_left _ g)) (List.nodup_append.mp nd).1
    have out : j ∉ l := fun g => (List.nodup_append.mp nd).2.2 _ g _ List.mem_cons_self rfl
    let F := penaltyAt p q (sweep p q 0 l) (sweep q 0 0 l) j
    obtain ⟨k,_,h⟩ := (range (j.length+1)).exists_max_image F
      ⟨0,mem_range.mpr (Nat.succ_pos _)⟩
    rw [sweep_append,sweep_append,sweep_cons,sweep_cons,sweep_nil,sweep_nil]
    refine ⟨_,hr.step s (a _ (List.mem_append_right _ List.mem_cons_self)) (partial_band H q l _)
      (absent_zero _ _ rfl out) (absent_zero _ _ rfl out) (x:=F k) ?_⟩
    intro u hu
    refine ⟨?_,h u (mem_range.mpr (Nat.lt_succ_of_le hu))⟩
    by_cases g : r <+: j
    · exact loss_nonneg (e.1 j g)
    rw [e.no_penalty _ _ l g]

lemma residual (p) (l : List Word) :
    (surplus q 0 (branch r l)).1 - (surplus p q l).2 =
    err (sweep p q 0 l) (sweep q 0 0 l) l.toFinset := by
  rw [←e.restrict]
  have g : (∑ a ∈ l.toFinset, freeTerm q 0 a).1 = (∑ a ∈ l.toFinset, freeTerm p q a).2 := by
    rw [Prod.fst_sum,Prod.snd_sum]
    exact sum_congr rfl (fun _ _ => rfl)
  rw [surplus,surplus,sum_add_distrib,sum_add_distrib,Prod.fst_add,Prod.snd_add,g,add_sub_add_left_eq_sub]
  rfl

end OnBranch

theorem supports (H : Growth p) : Supports p := by
  intro Q S s r _ q e
  obtain ⟨_,h⟩ := e.accurate H s (l:=Q.order S) (fun _ g => Q.mem.mp g) (Q.sorted S).1
  rw [e.income_eq H Q s,←sub_nonneg,e.residual,Q.as_set]
  exact (h S (TailOf.all _)).1

#print axioms supports
end
end Ties
