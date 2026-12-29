import SafeSweep
import Window

/-! Projection of the full state onto a branch, before and after any
number of insertions. -/
namespace Ties
open Finset
noncomputable section

def branch (r : Word) (l : List Word) := l.filter (fun w => decide (r <+: w))

variable {p f : Word → ℝ} {C E : State} {i a j w r : Word} {l : List Word} {k : ℕ}

@[simp] lemma branch_mem : a ∈ branch r l ↔ a ∈ l ∧ r <+: a := by
  simp [branch]

@[simp] lemma branch_set (r : Word) (l : List Word) :
    (branch r l).toFinset = cut r l.toFinset := by ext; simp

lemma branch_nodup (r : Word) (h : l.Nodup) : (branch r l).Nodup := h.filter _

lemma branch_count (r : Word) (h : l.Nodup) :
    (branch r l).length = #(cut r l.toFinset) := by
  rw [← branch_set,List.toFinset_card_of_nodup (branch_nodup _ h)]

def Match (r : Word) (C E : State) := ∀ u, r <+: u → C u = E u

lemma Match.part (e : Match r C E) (hr : r <+: j) (hk : r.length ≤ k) :
    part C j k j.length = part E j k j.length :=
  part_congr le_rfl fun u h hu => e u (depth_order hr h.1 (hk.trans hu))

lemma Match.add (p f) (e : Match r C E) (j : Word) :
    Match r (addSplit p f C j) (addSplit p f E j) := by
  intro u hu
  by_cases h : u <+: j
  · have k := hu.length_le
    have m := hu.trans h
    simp only [addSplit,evalPath,pathInput,e.part m k,e.part m (Nat.le_succ_of_le k),e u hu]
  · rw [away _ _ _ h,away _ _ _ h,e u hu]

theorem Match.project (p f) (e : Match r C E) (l : List Word) :
    Match r (sweep p f C l) (sweep p f E (branch r l)) := by
  induction l generalizing C E with
  | nil => exact e
  | cons j l ih =>
    by_cases h : r <+: j
    · rw [show branch r (j::l) = j :: branch r l by simp [branch,h],sweep_cons,sweep_cons]
      exact ih (e.add _ _ _)
    · rw [show branch r (j::l) = branch r l by simp [branch,h],sweep_cons]
      apply ih
      intro u hu
      rw [away _ _ _ (fun a => h (hu.trans a)),e u hu]

lemma projected (p f r l) :
    Match r (sweep p f 0 l) (sweep p f 0 (branch r l)) :=
  Match.project _ _ (fun _ _ => rfl) _

lemma bump_off (p : Word → ℝ) (h : ¬i <+: j) :
    bump p i j = 0 ∧ bonus (bump p i) j = 0 := by
  have a : j ≠ i := by rintro rfl; exact h (List.prefix_refl _)
  have b : j.dropLast ≠ i := fun e => h (e ▸ List.dropLast_prefix _)
  simp [bump,bonus,a,b]

lemma zero_vel_add (p : Word → ℝ) (h : ¬i <+: j)
    (e : ∀ a, (C a).2 = 0) : ∀ a, (addSplit p (bump p i) C j a).2 = 0 := by
  obtain ⟨s,t⟩ := bump_off p h
  intro a
  unfold addSplit
  split
  · simp [pushSoft,leaf,children,response,t,s]
  split
  · simp [evalPath,pushSoft,pathInput,leaf,part,Prod.snd_sum,e,response,t,s]
  · exact e _

lemma zero_vel_run (p : Word → ℝ) (h : ∀ j ∈ l, ¬i <+: j)
    (e : ∀ a, (C a).2 = 0) : ∀ a, (sweep p (bump p i) C l a).2 = 0 := by
  induction l generalizing C with
  | nil => exact e
  | cons j l ih =>
    rw [sweep_cons]
    exact ih (fun u hu => h _ (List.mem_cons_of_mem _ hu))
      (zero_vel_add _ (h _ List.mem_cons_self) e)

lemma other_branch (p : Word → ℝ) (l : List Word) (ha : ¬i <+: a) (hb : ¬a <+: i) :
    (sweep p (bump p i) 0 l a).2 = 0 := by
  rw [projected _ _ a _ _ (List.prefix_refl _)]
  apply zero_vel_run _ _ (fun _ => rfl)
  intro j hj hij
  exact (List.prefix_or_prefix_of_prefix hij (branch_mem.mp hj).2).elim ha hb

lemma free_off (p : Word → ℝ) (h : ¬i <+: j) : (freeTerm p (bump p i) j).2 = 0 := by
  obtain ⟨a,b⟩ := bump_off p h
  simp [freeTerm,children,leaf,a,b]

lemma no_row (p : Word → ℝ) (h : ∀ j ∈ l, ¬i <+: j) : row p l i = 0 := by
  rw [row,surplus,Prod.snd_sum]
  have z := zero_vel_run p (C:=0) h (fun _ => rfl)
  rw [sum_eq_zero,zero_div]
  intro j hj
  rw [Prod.snd_add,z,free_off p (h j (List.mem_toFinset.mp hj)),add_zero]

#print axioms projected
#print axioms other_branch
#print axioms no_row
end
end Ties
