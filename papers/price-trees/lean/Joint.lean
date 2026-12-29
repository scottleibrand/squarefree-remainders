import Carry
import SwapValue

/-! Restricting two successive path updates to their common ancestors. -/
namespace Ties
noncomputable section
variable {p f : Word → ℝ} {C : State} {i j a : Word} {k n : ℕ}

def duo (p f : Word → ℝ) (C : State) (i j : Word) :=
  addSplit p f (addSplit p f C i) j

def Meeting.swap (M : Meeting i i.length j) : Meeting j j.length i :=
  ⟨M.d,M.right,M.left,fun k h => (M.same k h).symm,
    fun k e u a => M.last k u e a.symm⟩

theorem private_input (p f C) (e : ¬i <+: j) : OffPath i i.length j C (addSplit p f C i) := by
  intro a h no
  apply away
  intro u
  apply no
  exact earlier_iff.mpr ⟨u,by rintro rfl; contradiction⟩

lemma known_input (p f C) (i : Word) (h : k ≤ n) (hn : n ≤ i.length) :
    pathInput p f C i k = pathInput p f C i n + part C i k n := by
  unfold pathInput
  rw [←part_split C i h hn]
  abel

lemma together (p f C) (i : Word) (h : k ≤ n) (hn : n ≤ i.length) :
    part (addSplit p f C i) i k n =
      swing (p i) (f i) (pathInput p f C i n) (part C i k n) := by
  rw [part_path _ _ _ h hn,evalPath,evalPath,known_input p f C i h hn,swing]

lemma duo_part (p f C) (M : Meeting i i.length j) (e : ¬i <+: j) (h : k ≤ M.d) (s : p i = p j) :
    part (duo p f C i j) i k M.d =
      mode (p i) (f i) (f j) (pathInput p f C i M.d)
        (pathInput p f C j M.d) (part C i k M.d) := by
  rw [duo,part_before _ M le_rfl,together _ _ _ _ h M.right,
      (private_input p f C e).input _ _ M le_rfl,
      ←part_before _ M le_rfl,together _ _ _ _ h M.left,←s,mode]

lemma opposite_part (p f C) (M : Meeting i i.length j) (e' : ¬j <+: i) (h : k ≤ M.d) (s : p i = p j) :
    part (duo p f C j i) i k M.d =
      mode (p i) (f j) (f i) (pathInput p f C j M.d)
        (pathInput p f C i M.d) (part C i k M.d) := by
  rw [part_before _ M le_rfl,part_before C M le_rfl,s]
  exact duo_part p f C M.swap e' h s.symm

lemma duo_out_side (p f C) (h : ¬ a <+: i) :
    duo p f C i j a = addSplit p f C j a := by
  have e : Match a C (addSplit p f C i) :=
    fun u hu => (away p f C (fun u' => h (hu.trans u'))).symm
  exact (e.add p f j _ (List.prefix_refl a)).symm

lemma duo_out (p f C) (M : Meeting i i.length j) (e : ¬i <+: j) (e' : ¬j <+: i) :
    Outside i M.d (duo p f C i j) (duo p f C j i) := by
  intro a no
  by_cases x : a <+: i
  · have y : ¬a <+: j := by
      intro y
      have u := earlier_iff.mpr ⟨x,show a ≠ i by rintro rfl; contradiction⟩
      have v := earlier_iff.mpr ⟨y,show a ≠ j by rintro rfl; contradiction⟩
      exact no ⟨x,(M.left_iff u).mp v⟩
    rw [duo_out_side p f C y,duo,away _ _ _ y]
  · rw [duo_out_side p f C x,duo,away _ _ _ x]

lemma same_of_parts {w : Word} {E : State} (e : Outside w n C E)
    (eq : ∀ k ≤ n, (part E w k n).1 = (part C w k n).1) : Same C E := by
  intro a
  by_cases h : OnPath w n a
  · have b := eq _ h.2.le
    rw [←part_step E w h.2,←part_step C w h.2,Prod.fst_add,Prod.fst_add,
        on_take h,eq _ h.2] at b
    exact add_right_cancel b
  · rw [e a h]

theorem duo_same (p f C) (H : Growth p) (M : Meeting i i.length j)
    (e : ¬i <+: j) (e' : ¬j <+: i) (s : p i = p j) :
    Same (duo p f C i j) (duo p f C j i) := by
  apply same_of_parts (duo_out _ _ _ M e e')
  intro k hk
  rw [duo_part _ _ _ M e hk s,opposite_part _ _ _ M e' hk s,mode_same (H.pos i)]

theorem duo_signal (p) (H : Growth p) (M : Meeting i i.length j)
    (e : ¬i <+: j) (e' : ¬j <+: i) (s : p i = p j)
    (z : ∀ a, (C a).2 = 0) :
    signal i M.d (p i) (duo p (bump p i) C i j) (duo p (bump p i) C j i) =
    fun k => jump ((pathInput p (bump p i) C i M.d).1/p i)
      ((pathInput p (bump p i) C j M.d).1/p i) ((part C i k.val M.d).1/p i) := by
  have ne : j ≠ i := by rintro rfl; exact e (List.prefix_refl _)
  have gi : bump p i i = p i := by simp [bump]
  have gj : bump p i j = 0 := by simp [bump,ne]
  have bi : bonus (bump p i) i = 0 := by
    unfold bonus
    split
    · rfl
    next t =>
      have q : i.dropLast ≠ i := by
        intro eq
        have l := congrArg List.length eq
        rw [List.length_dropLast] at l
        have pos := List.length_pos_iff.mpr t
        omega
      simp [bump,q]
  have bj := (bump_off p e).2
  funext k
  rw [signal,delta,duo_part _ _ _ M e k.isLt.le s,
    opposite_part _ _ _ M e' k.isLt.le s,gi,gj,Prod.snd_sub]
  apply mode_signal (H.pos _)
  all_goals simp [pathInput,leaf,part,Prod.snd_sum,z,bi,bj]

#print axioms duo_part
#print axioms duo_same
#print axioms duo_signal
end
end Ties
