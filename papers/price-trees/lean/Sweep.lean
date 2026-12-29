import Growth

/-! The ordered pressure recurrence with one directional derivative.
The bonus is attached to a split at birth. A projection to a subtree
retains its actual bonus. -/
namespace Ties
open Finset Real
noncomputable section

abbrev Cell := ℝ × ℝ
abbrev State := Word → Cell

def pushSoft (t u : ℝ) (x : Cell) : Cell :=
  (soft t x.1, response u x.2 (x.1/t))

def leaf (p f : Word → ℝ) (w : Word) : Cell := (bonus p w,bonus f w)
def children (p f : Word → ℝ) (w : Word) : Cell := (2*log 2*p w,2*log 2*f w)

/-- Starting bonus plus all coefficients on the path at depths at least k. -/
def pathInput (p f : Word → ℝ) (C : State) (j : Word) (k : ℕ) :=
  leaf p f j + part C j k j.length

def evalPath (p f : Word → ℝ) (C : State) (j : Word) (k : ℕ) :=
  pushSoft (p j) (f j) (pathInput p f C j k)

def addSplit (p f : Word → ℝ) (C : State) (j : Word) : State := fun a =>
  if a = j then pushSoft (p j) (f j) (leaf p f j) - children p f j
  else if earlier a j then evalPath p f C j a.length - evalPath p f C j (a.length+1)
  else C a

def sweep (p f : Word → ℝ) (C : State) (l : List Word) := l.foldl (addSplit p f) C

def freeTerm (p f : Word → ℝ) (a : Word) := children p f a - leaf p f a - (p a,f a)

def surplus (p f : Word → ℝ) (l : List Word) : Cell :=
  ∑ a ∈ l.toFinset, (freeTerm p f a + sweep p f 0 l a)

def bump (p : Word → ℝ) (i : Word) := fun j : Word => if j = i then p i else 0

def row (p : Word → ℝ) (l : List Word) (i : Word) := (surplus p (bump p i) l).2 / p i

variable {p f : Word → ℝ} {C D : State} {a j w r : Word} {k n m : ℕ} {l : List Word}

@[simp] lemma sweep_nil (p f C) : sweep p f C [] = C := rfl
lemma sweep_cons (p f C j l) :
    sweep p f C (j::l) = sweep p f (addSplit p f C j) l := rfl
lemma sweep_append (p f C l s) :
    sweep p f C (l++s) = sweep p f (sweep p f C l) s := List.foldl_append

lemma at_birth (p f C j) :
    addSplit p f C j j = pushSoft (p j) (f j) (leaf p f j) - children p f j := by
  simp [addSplit]

lemma at_ancestor (p f C) (h : earlier a j) :
    addSplit p f C j a = evalPath p f C j a.length - evalPath p f C j (a.length+1) := by
  simp [addSplit,h,(earlier_iff.mp h).2]

lemma away (p f C) (h : ¬ a <+: j) : addSplit p f C j a = C a := by
  have ne : a ≠ j := by rintro rfl; exact h (List.prefix_refl _)
  simp [addSplit,ne,earlier,OnPath,h]

lemma input_step (p f C) (h : earlier a j) :
    pathInput p f C j a.length = pathInput p f C j (a.length+1) + C a := by
  unfold pathInput
  rw [← part_step C j h.2,on_take h]
  abel

lemma input_band_end (p f C) (j : Word) : pathInput p f C j j.length = leaf p f j := by
  rw [pathInput,part_nil _ _ le_rfl,add_zero]

lemma part_path (p f C) (h : k ≤ n) (e : n ≤ j.length) :
    part (addSplit p f C j) j k n = evalPath p f C j k - evalPath p f C j n := by
  have q := sum_Ico_sub (evalPath p f C j) h
  rw [←neg_sub (evalPath p f C j n),← q, ← sum_neg_distrib]
  apply sum_congr rfl
  intro x hx
  have lt := (mem_Ico.mp hx).2.trans_le e
  rw [at_ancestor p f C (take_mem le_rfl lt),List.length_take_of_le lt.le,neg_sub]

lemma path_add (p f C) (M : Meeting w n j) (hn : n ≤ w.length)
    (out : ¬ OnPath w n j) (k : ℕ) :
    part (addSplit p f C j) w k n =
    part C w (max k M.d) n + (evalPath p f C j k - evalPath p f C j (max k M.d)) := by
  have keep (s : ℕ) (hs : M.d ≤ s) :
      part (addSplit p f C j) w s n = part C w s n := by
    apply part_congr hn
    intro u hu lu
    have ne : u ≠ j := by rintro rfl; contradiction
    have no : ¬ earlier u j := fun e => (lt_of_le_of_lt (hs.trans lu) ((M.left_iff hu).mp e)).false
    simp [addSplit,ne,no]
  rcases le_total M.d k with h|h
  · rw [max_eq_left h,sub_self,add_zero,keep k h]
  · rw [max_eq_right h,←part_split _ _ h M.left,keep _ le_rfl,
       part_before (addSplit p f C j) M le_rfl,part_path _ _ _ h M.right,add_comm]

lemma path_input_sum (p f C) (M : Meeting w n j) (k : ℕ) :
    pathInput p f C j k =
      pathInput p f C j (max k M.d) + (part C w k n - part C w (max k M.d) n) := by
  rcases le_total M.d k with h|h
  · rw [max_eq_left h,sub_self,add_zero]
  · unfold pathInput
    rw [max_eq_right h,←part_split C w h M.left,←part_split C j h M.right,
       part_before C M le_rfl]
    abel

#print axioms part_path
#print axioms path_add
#print axioms path_input_sum
end
end Ties
