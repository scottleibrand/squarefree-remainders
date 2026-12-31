import TripleFirst
namespace TripleCount
open MeasureTheory Finset Real
noncomputable section
variable {m r : ℕ} {v t b η : ℝ}

def lost (m : ℕ) (t : ℝ) (g : ℕ → ℝ) := ⋃ r ∈ range (m+1), crash m t g r
def survive (m : ℕ) (t : ℝ) (g : ℕ → ℝ) := finishSet (m+1) t \ lost m t g

lemma crashMeas (hr : r ∈ range (m+1)) (t : ℝ) (g : ℕ → ℝ) :
    MeasurableSet (crash m t g r) := by
  rw [crashCut (show r+(m-r)=m by have := mem_range.mp hr;omega)]
  exact (firstMeas _ (breachMeas _ _)).inter (finishMeas _ _)

lemma lostMeas (m : ℕ) (t : ℝ) (g : ℕ → ℝ) : MeasurableSet (lost m t g) :=
  MeasurableSet.biUnion (countable_toSet _) fun _ h => crashMeas h t g

lemma lostSub (m : ℕ) (t : ℝ) (g : ℕ → ℝ) : lost m t g ⊆ finishSet (m+1) t := by
  intro x hx
  obtain ⟨_,_,h⟩ := Set.mem_iUnion₂.mp hx
  exact h.1

theorem surviveSpec {g : ℕ → ℝ} {x : Times (m+1)} (hx : x ∈ survive m t g)
    (r : ℕ) (hr : r ≤ m) : g r ≤ partialTime x r := by
  induction r using Nat.strong_induction_on with
  | h r ih =>
    by_contra! f
    exact hx.2 (Set.mem_iUnion₂.mpr ⟨r,mem_range.mpr (Nat.lt_succ_of_le hr),
      hx.1,f,fun j hj => ih j hj (hj.le.trans hr)⟩)

theorem crashSum (hv : 0 < v) (m : ℕ) (t : ℝ) (g : ℕ → ℝ) :
    (∫ x in lost m t g, iidWeight v x) =
      ∑ r ∈ range (m+1), ∫ x in crash m t g r, iidWeight v x := by
  refine integral_biUnion_finset _ (fun _ h => crashMeas h t g) ?_
    (fun r _ => iidInt hv (fun _ h => h.1.1))
  intro i _ j _ ne
  refine Set.disjoint_left.mpr ?_
  intro x hi hj
  rcases lt_or_gt_of_ne ne with h|h
  · exact hi.2.1.not_ge (hj.2.2 i h)
  · exact hj.2.1.not_ge (hi.2.2 j h)

theorem ballot (hv : 0 < v) (hb : 1 < b) (he : 0 < η) (ht : 1 < t)
    (g : ℕ → ℝ) (wall : ∀ r ≤ m, η*(t-1) ≤ r*(t-1)-(m:ℝ)*b*g r) :
    (1-exp (-((b-1)/b*η))) * (∫ x in finishSet (m+1) t, iidWeight v x) ≤
      ∫ x in survive m t g, iidWeight v x := by
  have int : IntegrableOn (iidWeight v) (finishSet (m+1) t) :=
    iidInt hv fun _ h => h.1
  let f := fun i => b*g i
  have h : exp ((b-1)/b*η)*(∫ x in lost m t g, iidWeight v x) ≤
      ∫ x in finishSet (m+1) t, iidWeight v x := by
    have mono : (∫ x in lost m t f, iidWeight v x) ≤ ∫ x in finishSet (m+1) t, iidWeight v x :=
      setIntegral_mono_set int (ae_of_all _ fun _ =>
        prod_nonneg fun _ _ => mul_nonneg hv.le (exp_pos _).le) (ae_of_all _ fun _ h => lostSub m t f h)
    refine le_trans ?_ mono
    rw [crashSum hv,crashSum hv,mul_sum]
    exact sum_le_sum fun r hr => crashGain hv hb he ht g
      (Nat.le_of_lt_succ (mem_range.mp hr)) (wall r (Nat.le_of_lt_succ (mem_range.mp hr)))
  have eq : (∫ x in finishSet (m+1) t, iidWeight v x) =
      (∫ x in survive m t g, iidWeight v x) + ∫ x in lost m t g, iidWeight v x := by
    have u : survive m t g ∪ lost m t g = finishSet (m+1) t :=
      Set.sdiff_union_of_subset (lostSub m t g)
    rw [← u]
    exact setIntegral_union Set.disjoint_sdiff_left (lostMeas _ _ _)
      (int.mono_set Set.sdiff_subset) (int.mono_set (lostSub m t g))
  have d := mul_le_mul_of_nonneg_left h (exp_pos (-((b-1)/b*η))).le
  rw [←mul_assoc,←exp_add,neg_add_cancel,exp_zero,one_mul] at d
  linarith only [eq,d]
end
end TripleCount
#print axioms TripleCount.ballot
#print axioms TripleCount.surviveSpec
