import TripleProjection
namespace TripleCount.Occupation
open Real Set MeasureTheory
noncomputable section

def paths (d : ℕ → ℝ) (n : ℕ) (E : Set ℝ) : Set (Times n) :=
  {x | (∀ i, 0 ≤ x i) ∧ (∀ i ≤ n, 0 ≤ walk d x i) ∧ walk d x n ∈ E}

variable {n : ℕ} {d : ℕ → ℝ} {E : Set ℝ}

lemma pathsMeas (me : MeasurableSet E) : MeasurableSet (paths d n E) := by
  unfold paths
  simp only [Set.ofPred_and,Set.ofPred_forall]
  exact (MeasurableSet.iInter fun i => measurableSet_le measurable_const (by fun_prop)).inter
    ((MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
      measurableSet_le measurable_const (walkCont d n i).measurable).inter
        (me.preimage (walkCont d n n).measurable))

lemma sumWalk (d : ℕ → ℝ) (x : Times n) :
    walk d x n = totalGap x - meanSum d n := by
  rw [walk,Finset.sum_sub_distrib,show (∑ i ∈ Finset.range n, gaps x i) =
    totalGap x from fullTime x,meanSum]

lemma boundedPaths {U : ℝ} (h : E ⊆ Iic U) :
    paths d n E ⊆ Icc 0 (fun _ => U + meanSum d n) := by
  intro x hx
  have z : walk d x n ≤ U := h hx.2.2
  rw [sumWalk] at z
  exact ⟨hx.1,fun i => (Finset.single_le_sum (f:=x)
    (fun j _ => hx.1 j) (Finset.mem_univ i)).trans (sub_le_iff_le_add.mp z)⟩

lemma projectPaths (pos : E ⊆ Ici 0) (x : Times (n+1)) :
    x ∈ paths d (n+1) E ↔ walk d x (n+1) ∈ E ∧
      headGaps x ∈ paths d n (Icc 0 (walk d x (n+1)+d n)) := by
  have e := newSlot d x
  constructor
  · rintro ⟨a,b,c⟩
    have q (i) (hi : i ≤ n) : 0 ≤ walk d (headGaps x) i := by
      rw [←prev d x hi];exact b i (by omega)
    exact ⟨c,fun i => a i.castSucc,q,q _ le_rfl,by linarith [a (Fin.last n)]⟩
  · rintro ⟨p,a,b,_,u⟩
    refine ⟨?_,?_,p⟩
    · intro i
      refine Fin.lastCases ?_ (fun i => a i) i
      linarith
    · intro i hi
      rcases eq_or_lt_of_le hi with rfl|l
      · exact pos p
      rw [prev d x (Nat.le_of_lt_succ l)]
      exact b _ (Nat.le_of_lt_succ l)

lemma projectSymm (d : ℕ → ℝ) (t : ℝ) (x : Times n) :
    let z := (project d n).symm (t,x)
    walk d z (n+1) = t ∧ headGaps z = x := by
  have h := projectEq d ((project d n).symm (t,x))
  rw [MeasurableEquiv.apply_symm_apply] at h
  exact Prod.mk.inj h.symm

theorem fibresEq {U : ℝ} (me : MeasurableSet E) (pos : E ⊆ Ici 0) (bd : E ⊆ Iic U)
    (n : ℕ) (G : ℝ → ℝ → ℝ)
    (cg : Continuous (fun z : ℝ × ℝ => G z.1 z.2)) :
    (∫ z in paths d (n+1) E, G (walk d z (n+1)) (visits d z)) =
      ∫ t in E, ∫ x in paths d n (Icc 0 (t+d n)), G t (visits d x+exp (-t)) := by
  let F := fun z : Times (n+1) => G (walk d z (n+1)) (visits d z)
  let A := paths d (n+1) E
  let e := project d n
  let g := A.indicator F ∘ e.symm
  have mp := projectVolume d n
  have ma : MeasurableSet A := pathsMeas me
  have c : Continuous F := cg.comp ((walkCont d (n+1) (n+1)).prodMk (visitsCont d))
  have int : Integrable g ((MeasureTheory.volume : Measure ℝ).prod
      (MeasureTheory.volume : Measure (Times n))) := by
    apply (mp.integrable_comp_emb e.measurableEmbedding).mp
    have q : g ∘ e = A.indicator F := by ext x;simp [g]
    rw [q]
    exact (integrable_indicator_iff ma).mpr
      ((c.locallyIntegrable.integrableOn_isCompact isCompact_Icc).mono_set (boundedPaths bd))
  have eq : (∫ z in A, F z) = ∫ y, g y := by
    rw [←integral_indicator ma,←mp.integral_comp']
    simp [g,e]
  refine eq.trans ((integral_prod _ int).trans ?_)
  rw [←integral_indicator me]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  by_cases ht : t ∈ E
  · rw [Set.indicator_of_mem ht,←integral_indicator (pathsMeas measurableSet_Icc)]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    obtain ⟨w,h⟩ := projectSymm d t x
    have test := projectPaths (d:=d) pos ((project d n).symm (t,x))
    rw [w,h,and_iff_right ht] at test
    by_cases hx : x ∈ paths d n (Icc 0 (t+d n))
    · have th := test.mpr hx
      simp [g,A,F,e,th,w,h,newVisit,hx]
    · have th := mt test.mp hx
      simp [g,A,e,th,hx]
  · rw [Set.indicator_of_notMem ht]
    change (∫ x : Times n, g (t,x)) = 0
    have zero (x : Times n) : g (t,x) = 0 := by
      obtain ⟨w,_⟩ := projectSymm d t x
      simp [g,A,e,Set.indicator,projectPaths pos,w,ht]
    simp_rw [zero]
    exact integral_zero _ _
end
end TripleCount.Occupation
#print axioms TripleCount.Occupation.fibresEq
