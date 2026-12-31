import TripleEndpointVisits
namespace TripleCount.Occupation
open Real Finset MeasureTheory
noncomputable section

variable {n : ℕ}
def headGaps (x : Times (n+1)) : Times n := fun i => x i.castSucc

lemma prev (d : ℕ → ℝ) (x : Times (n+1)) {i : ℕ} (h : i ≤ n) :
    walk d x i = walk d (headGaps x) i := by
  refine sum_congr rfl fun j hj => ?_
  have q := (mem_range.mp hj).trans_le h
  rw [gaps,gaps,dite_eq_left (Nat.lt_succ_of_lt q),dite_eq_left q]
  rfl

lemma newSlot (d : ℕ → ℝ) (x : Times (n+1)) :
    walk d x (n+1) = x (Fin.last n) + (walk d (headGaps x) n - d n) := by
  rw [←prev d x le_rfl,walk,walk,sum_range_succ,gaps,dite_eq_left (Nat.lt_succ_self _)]
  change _ + (x (Fin.last n)-d n) = _
  ring

lemma newVisit (d : ℕ → ℝ) (x : Times (n+1)) :
    visits d x = visits d (headGaps x) + exp (-walk d x (n+1)) := by
  unfold visits
  rw [sum_range_succ]
  congr 1
  exact sum_congr rfl fun i hi => by rw [prev d x (show i+1 ≤ n from mem_range.mp hi)]

lemma walkCont (d : ℕ → ℝ) (n i : ℕ) : Continuous (fun x : Times n => walk d x i) := by
  have g (j : ℕ) : Continuous (fun x : Times n => gaps x j) := by
    by_cases h : j < n <;> simp [gaps,h] <;> fun_prop
  unfold walk
  fun_prop

def skew (d : ℕ → ℝ) (n : ℕ) : (ℝ × Times n) ≃ᵐ (ℝ × Times n) where
  toFun z := (z.1+(walk d z.2 n-d n),z.2)
  invFun z := (z.1-(walk d z.2 n-d n),z.2)
  left_inv := by intro z;simp
  right_inv := by intro z;simp
  measurable_toFun := (measurable_fst.add (((walkCont d n n).measurable.comp
    measurable_snd).sub_const _)).prodMk measurable_snd
  measurable_invFun := (measurable_fst.sub (((walkCont d n n).measurable.comp
    measurable_snd).sub_const _)).prodMk measurable_snd

def project (d : ℕ → ℝ) (n : ℕ) : Times (n+1) ≃ᵐ (ℝ × Times n) :=
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) (Fin.last n)).trans (skew d n)

lemma projectEq (d : ℕ → ℝ) (x : Times (n+1)) :
    project d n x = (walk d x (n+1),headGaps x) := by
  have p : (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) (Fin.last n)) x =
      (x (Fin.last n),headGaps x) := by
    change (x (Fin.last n),fun i : Fin n => x ((Fin.last n).succAbove i)) = _
    simp; rfl
  rw [project,MeasurableEquiv.trans_apply,p,newSlot]
  rfl

theorem projectVolume (d : ℕ → ℝ) (n : ℕ) :
    MeasurePreserving (project d n) MeasureTheory.volume MeasureTheory.volume := by
  have h : MeasurePreserving (skew d n) MeasureTheory.volume MeasureTheory.volume := by
    refine ⟨(skew d n).measurable,?_⟩
    ext E me
    rw [Measure.map_apply (skew d n).measurable me]
    let μ := (MeasureTheory.volume : Measure ℝ).prod (MeasureTheory.volume : Measure (Times n))
    change μ _ = μ _
    unfold μ
    rw [Measure.prod_apply_symm (me.preimage (skew d n).measurable),Measure.prod_apply_symm me]
    apply lintegral_congr
    intro x
    exact measure_preimage_add_right MeasureTheory.volume (walk d x n-d n) ((fun t => (t,x)) ⁻¹' E)
  exact h.comp (volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => ℝ) (Fin.last n))
end
end TripleCount.Occupation
#print axioms TripleCount.Occupation.projectVolume
