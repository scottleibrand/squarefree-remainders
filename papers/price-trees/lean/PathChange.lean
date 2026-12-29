import Projection

/-! Two traversals may agree away from a fixed segment on the path to w.
Every later update can be compared using only two cumulative differences
on that path, one above and one below the part being updated. -/
namespace Ties
open Finset
noncomputable section

def Outside (w : Word) (n : ℕ) (C E : State) :=
  ∀ a, ¬ OnPath w n a → E a = C a

def OffPath (w : Word) (n : ℕ) (j : Word) (C E : State) :=
  ∀ a, a <+: j → ¬ OnPath w n a → E a = C a

def delta (w : Word) (n : ℕ) (C E : State) (k : ℕ) :=
  part E w k n - part C w k n

variable {p f : Word → ℝ} {C E : State} {j w a : Word} {k n : ℕ}

lemma OnPath.up (e : OnPath w n a) (h : j <+: a) : OnPath w n j :=
  ⟨h.trans e.1,h.length_le.trans_lt e.2⟩

lemma Outside.off (h : Outside w n C E) (j : Word) : OffPath w n j C E :=
  fun u _ => h u

lemma OffPath.part (h : OffPath w n j C E) (M : Meeting w n j) (e : M.d ≤ k) :
    part E j k j.length = part C j k j.length := by
  apply part_congr le_rfl
  intro u hu lu
  exact h u hu.1 (fun x => ((M.right_iff hu).mp x).not_ge (e.trans lu))

lemma OffPath.input (p f) (h : OffPath w n j C E) (M : Meeting w n j) (e : M.d ≤ k) :
    pathInput p f E j k = pathInput p f C j k := by rw [pathInput,pathInput,h.part M e]

lemma OffPath.add (p f) (h : OffPath w n j C E) :
    OffPath w n j (addSplit p f C j) (addSplit p f E j) := by
  intro a ha no
  by_cases e : a = j
  · subst a; rw [at_birth,at_birth]
  have l := earlier_iff.mpr ⟨ha,e⟩
  obtain ⟨M⟩ := meet_exists w n j
  have d : M.d ≤ a.length := le_of_not_gt fun h' => no ((M.right_iff l).mpr h')
  rw [at_ancestor _ _ _ l,at_ancestor _ _ _ l,evalPath,evalPath,evalPath,evalPath,
    h.input _ _ M d,h.input _ _ M (Nat.le_succ_of_le d)]

lemma Outside.add (p f) (h : Outside w n C E) (j : Word) :
    Outside w n (addSplit p f C j) (addSplit p f E j) := by
  intro a e
  by_cases g : a <+: j
  · exact (h.off j).add _ _ a g e
  rw [away _ _ _ g,away _ _ _ g,h a e]

lemma OffPath.change (p f) (h : OffPath w n j C E) (M : Meeting w n j) (k : ℕ) :
    pathInput p f E j k =
      pathInput p f C j k + delta w n C E k - delta w n C E (max k M.d) := by
  rw [path_input_sum p f E M k,path_input_sum p f C M k,h.input _ _ M (le_max_right _ _)]
  unfold delta
  abel

theorem OffPath.update (p f) (h : OffPath w n j C E) (M : Meeting w n j)
    (hn : n ≤ w.length) (out : ¬OnPath w n j) (k : ℕ) :
    delta w n (addSplit p f C j) (addSplit p f E j) k =
      delta w n C E (max k M.d) + (evalPath p f E j k - evalPath p f C j k) := by
  unfold delta
  rw [path_add _ _ _ M hn out k,path_add _ _ _ M hn out k]
  have eq : evalPath p f E j (max k M.d) = evalPath p f C j (max k M.d) := by
    rw [evalPath,evalPath,h.input _ _ M (le_max_right k M.d)]
  rw [eq]
  abel

lemma delta_zero (C E : State) (w : Word) (h : n ≤ k) : delta w n C E k = 0 := by
  rw [delta,part_nil _ _ h,part_nil _ _ h,sub_self]

def Same (C E : State) := ∀ a, (E a).1 = (C a).1

lemma Same.part (h : Same C E) (w : Word) (k n : ℕ) :
    (part E w k n).1 = (part C w k n).1 := by
  simp only [Ties.part,Prod.fst_sum]
  exact sum_congr rfl (fun _ _ => h _)

lemma Same.atInput (p f) (h : Same C E) (j : Word) (k : ℕ) :
    (pathInput p f E j k).1 = (pathInput p f C j k).1 := by
  simp only [pathInput,Prod.fst_add,h.part]

lemma Same.add (p f) (h : Same C E) (j : Word) :
    Same (addSplit p f C j) (addSplit p f E j) := by
  intro a
  by_cases hj : a = j
  · subst j; rw [at_birth,at_birth]
  by_cases ep : a <+: j
  · have e := earlier_iff.mpr ⟨ep,hj⟩
    rw [at_ancestor _ _ _ e,at_ancestor _ _ _ e]
    simp only [Prod.fst_sub,evalPath,pushSoft,h.atInput]
  rw [away _ _ _ ep,away _ _ _ ep,h a]

/-- The slopes mix, although the values agree. -/
theorem OffPath.mix (p f) (h : OffPath w n j C E) (M : Meeting w n j)
    (hn : n ≤ w.length) (out : ¬OnPath w n j) (s : Same C E) (k : ℕ) :
    (delta w n (addSplit p f C j) (addSplit p f E j) k).2 =
      (1-gate ((pathInput p f C j k).1 / p j))*(delta w n C E (max k M.d)).2 +
      gate ((pathInput p f C j k).1 / p j)*(delta w n C E k).2 := by
  rw [h.update _ _ M hn out k]
  simp only [Prod.snd_add,Prod.snd_sub,evalPath,pushSoft,response,s.atInput]
  rw [h.change p f M k]
  simp only [Prod.snd_add,Prod.snd_sub]
  ring

#print axioms OffPath.update
#print axioms OffPath.mix
end
end Ties
