import TripleDilation
namespace TripleCount
open Real MeasureTheory Finset
open scoped Pointwise
noncomputable section

variable {r n m k : ℕ} {t b v η : ℝ}
def beginCut (h : r+k=n) : Split r k n := finSumFinEquiv.trans (finCongr h)

lemma samePrefix (h : r+k=n) (x : Times n) (i : ℕ) (hi : i ≤ r) :
    partialTime (splitAt (beginCut h) x).1 i = partialTime x i := by
  apply sum_congr rfl
  intro j hj
  have a := lt_of_lt_of_le (mem_range.mp hj) hi
  have d : j < n := by omega
  unfold gaps
  rw [dite_eq_left a,dite_eq_left d]
  rfl

lemma fullTime (x : Times n) : partialTime x n = totalGap x := by
  symm
  refine sum_bij (fun i _ => i.val) (fun i _ => mem_range.mpr i.isLt)
    (fun _ _ _ _ e => Fin.ext e) ?_ ?_
  · exact fun j h => ⟨⟨j,mem_range.mp h⟩,mem_univ _,rfl⟩
  · intro i _
    simp [gaps]

lemma scaleTime (b : ℝ) (x : Times n) (i : ℕ) :
    partialTime (b • x) i = b * partialTime x i := by
  unfold partialTime
  rw [mul_sum]
  apply sum_congr rfl
  intro j hj
  by_cases h : j < n <;> simp [gaps,h]

def breach (g : ℕ → ℝ) (r : ℕ) : Set (Times r) :=
  {x | (∀ i, 0 ≤ x i) ∧ partialTime x r < g r ∧ ∀ j < r, g j ≤ partialTime x j}

lemma breachMeas (g : ℕ → ℝ) (r : ℕ) : MeasurableSet (breach g r) := by
  have p (j : ℕ) : Measurable (fun x : Times r => partialTime x j) := by
    apply Finset.measurable_fun_sum
    intro i _
    by_cases h : i < r
    · simp only [gaps,dite_eq_left h];exact measurable_pi_apply _
    · simp only [gaps,dite_eq_right h];exact measurable_const
  unfold breach
  simp only [Set.ofPred_and,Set.ofPred_forall]
  exact (MeasurableSet.iInter fun i => measurableSet_le measurable_const (measurable_pi_apply i)).inter
    ((measurableSet_lt (p r) measurable_const).inter (MeasurableSet.iInter fun j =>
      MeasurableSet.iInter fun _ => measurableSet_le measurable_const (p j)))

lemma scaleBreach (hb : 0 < b) (g : ℕ → ℝ) (r : ℕ) :
    b • breach g r = breach (fun i => b*g i) r := by
  ext x
  rw [Set.mem_smul_set_iff_inv_smul_mem₀ hb.ne']
  simp only [breach,Set.mem_ofPred_eq,Pi.smul_apply,smul_eq_mul,scaleTime,
    inv_mul_lt_iff₀ hb,le_inv_mul_iff₀ hb,mul_zero]

def crash (m : ℕ) (t : ℝ) (g : ℕ → ℝ) (r : ℕ) : Set (Times (m+1)) :=
  {x | x ∈ finishSet (m+1) t ∧ partialTime x r < g r ∧ ∀ j < r, g j ≤ partialTime x j}

lemma crashCut (h : r+k=m) (t : ℝ) (g : ℕ → ℝ) :
    crash m t g r = firstEvent (beginCut (show r+(k+1)=m+1 by omega)) (breach g r) ∩
      finishSet (m+1) t := by
  have e : r+(k+1)=m+1 := by omega
  ext x
  constructor
  · rintro ⟨u,a,b⟩
    refine ⟨⟨u.1,((splitSign (beginCut e) x).mp u.1).1,?_,fun j hj => ?_⟩,u⟩
    · rwa [samePrefix e x r le_rfl]
    · rw [samePrefix e x j hj.le];exact b j hj
  · rintro ⟨⟨_,_,a,b⟩,u⟩
    rw [samePrefix e x r le_rfl] at a
    exact ⟨u,a,fun j hj => by simpa only [samePrefix e x j hj.le] using b j hj⟩

theorem crashGain (hv : 0 < v) (hb : 1 < b) (he : 0 < η) (ht : 1 < t)
    (g : ℕ → ℝ) (hr : r ≤ m) (h : η*(t-1) ≤ r*(t-1)-(m:ℝ)*b*g r) :
    exp ((b-1)/b*η) * (∫ x in crash m t g r, iidWeight v x) ≤
      ∫ x in crash m t (fun i => b*g i) r, iidWeight v x := by
  let k := m-r
  have e : r+k=m := by unfold k;omega
  have eq : (r:ℝ)+k = m := by exact_mod_cast e
  rw [crashCut e,crashCut e,firstFinish _ _ _ (breachMeas _ _) (fun x hx => hx.1),
    firstFinish _ _ _ (breachMeas _ _) (fun x hx => hx.1),← scaleBreach (by linarith : 0 < b)]
  have sb (x : Times r) (hx : x ∈ breach g r) : b*totalGap x < b*g r :=
    mul_lt_mul_of_pos_left ((fullTime x) ▸ hx.2.1) (by linarith)
  refine dilateBlock hv hb he.le (breachMeas _ _) (fun x hx => hx.1) ?_ ?_
  · intro x hx
    have em : 0 < (m:ℝ) := by
      by_contra! z
      have mm := le_antisymm z (Nat.cast_nonneg _)
      have rr := le_antisymm ((show (r:ℝ) ≤ m by exact_mod_cast hr).trans z) (Nat.cast_nonneg _)
      rw [mm,rr] at h
      nlinarith
    apply (sb x hx).trans
    apply lt_of_mul_lt_mul_left _ em.le
    nlinarith [mul_nonneg (sub_nonneg.mpr (show (r:ℝ) ≤ m by exact_mod_cast hr))
      (sub_nonneg.mpr ht.le)]
  · intro x hx
    rw [eq]
    linarith only [h,mul_le_mul_of_nonneg_left (sb x hx).le (Nat.cast_nonneg (α:=ℝ) m)]
end
end TripleCount
#print axioms TripleCount.crashGain
