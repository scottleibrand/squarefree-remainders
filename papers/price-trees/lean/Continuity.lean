import Sorting

/-! With finitely many sites the optimal value is continuous even
when newly chosen prices cross other prices. -/
namespace Ties
open Real Finset
noncomputable section
variable {P : ℝ → Word → ℝ} {I : Set ℝ} {C : ℝ → State}

structure Varies (P : ℝ → Word → ℝ) (I : Set ℝ) : Prop where
  growth : ∀ x ∈ I, Growth (P x)
  varies : ∀ a, ContinuousOn (fun x => P x a) I

def ChangesOn (C : ℝ → State) (I : Set ℝ) :=
  ∀ a, ContinuousOn (fun x => (C x a).1) I

namespace Varies
variable (H : Varies P I)
include H

lemma leaf (a : Word) : ContinuousOn (fun x => bonus (P x) a) I := by
  by_cases h : a = []
  · simp only [bonus,h,ite_true]; exact continuousOn_const
  simp only [bonus,h,ite_false]
  exact continuousOn_const.mul (H.varies _)

lemma softAt {F : ℝ → ℝ} (b : ContinuousOn F I) (a : Word) :
    ContinuousOn (fun x => soft (P x a) (F x)) I := by
  have nonzero : ∀ x ∈ I, P x a ≠ 0 := fun x h => ((H.growth x h).pos _).ne'
  have expC : ContinuousOn (fun x => exp (F x / P x a)) I :=
    Real.continuous_exp.comp_continuousOn (b.div (H.varies a) nonzero)
  have sumC : ContinuousOn (fun x => 2 + exp (F x/P x a)) I := continuousOn_const.add expC
  exact (H.varies a).mul (sumC.log (by intro x _; positivity))

lemma input (h : ChangesOn C I) (j : Word) (k : ℕ) :
    ContinuousOn (fun x => (evalPath (P x) 0 (C x) j k).1) I := by
  apply H.softAt (F:=fun x => (pathInput (P x) 0 (C x) j k).1)
  simp only [pathInput,Prod.fst_add,Ties.leaf,part,Prod.fst_sum]
  exact (H.leaf _).add (continuousOn_finsetSum _ fun _ _ => h _)

lemma step (h : ChangesOn C I) (j : Word) :
    ChangesOn (fun x => addSplit (P x) 0 (C x) j) I := by
  intro i
  by_cases e : i = j
  · subst i
    simp only [at_birth,Prod.fst_sub,pushSoft,Ties.leaf,children]
    exact (H.softAt (H.leaf j) j).sub (continuousOn_const.mul (H.varies j))
  by_cases u : i <+: j
  · simp only [at_ancestor _ _ _ (earlier_iff.mpr ⟨u,e⟩),Prod.fst_sub]
    exact (H.input h _ _).sub (H.input h _ _)
  simp only [away _ _ _ u]
  exact h _

lemma run (l : List Word) : ChangesOn (fun x => sweep (P x) 0 0 l) I := by
  induction l using List.reverseRecOn with
  | nil => exact fun _ => continuousOn_const
  | append_singleton l j ih =>
    simp only [sweep_append,sweep_cons,sweep_nil]
    exact H.step ih _

theorem fixed (l : List Word) : ContinuousOn (fun x => (surplus (P x) 0 l).1) I := by
  simp only [surplus,Prod.fst_sum,Prod.fst_add,freeTerm,children,Ties.leaf,Prod.fst_sub]
  exact continuousOn_finsetSum _ fun a _ =>
    (((continuousOn_const.mul (H.varies a)).sub (H.leaf a)).sub (H.varies a)).add (H.run l _)

theorem optimal (S : Finset Word) (ne : I.Nonempty) :
    ContinuousOn (fun x => cost (P x) S) I := by
  classical
  let T := S.toList.permutations.toFinset.filter ParentsFirst
  have best (x) (g : x ∈ I) : (Priority.basic (P x)).order S ∈ T := by
    apply mem_filter.mpr
    have a := (Priority.basic (P x)).sorted S
    refine ⟨List.mem_toFinset.mpr (List.mem_permutations.mpr ?_),a.parents (H.growth _ g)⟩
    exact (List.perm_ext_iff_of_nodup a.1 (nodup_toList S)).mpr (by simp)
  obtain ⟨z,hz⟩ := ne
  have ht : T.Nonempty := ⟨_,best z hz⟩
  let F := fun (l : List Word) (x : ℝ) => (surplus (P x) 0 l).1
  refine (ContinuousOn.finset_sup' (f:=F) ht (fun j _ => H.fixed j)).congr ?_
  intro x hx
  rw [Finset.sup'_apply]
  apply le_antisymm
  · exact le_sup' (fun l => F l x) (best x hx)
  refine sup'_le ht _ ?_
  intro l hl
  obtain ⟨a,b⟩ := mem_filter.mp hl
  have perm := List.mem_permutations.mp (List.mem_toFinset.mp a)
  exact sort_max (H.growth _ hx) ((Priority.basic _).sorted S) b
    (fun _ => (Priority.mem _).trans (mem_toList.symm.trans perm.mem_iff.symm))

end Varies
#print axioms Varies.optimal
end
end Ties
