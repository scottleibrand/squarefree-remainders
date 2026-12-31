import TripleSplit
namespace TripleCount
open MeasureTheory Finset Real
noncomputable section

variable {m r s : ℕ} {v a D : ℝ}

def failure (r : ℕ) (v a D : ℝ) := {x : Times r | (∀ i, 0 ≤ x i) ∧ extreme v a D x}

lemma failureMeas : MeasurableSet (failure r v a D) := by
  unfold failure extreme totalGap
  simp only [Set.ofPred_and,Set.ofPred_forall]
  exact (MeasurableSet.iInter fun i => measurableSet_le measurable_const
    (measurable_pi_apply i)).inter (measurableSet_le (by fun_prop) measurable_const)

lemma firstMeas (e : Split r s m) {A : Set (Times r)} (h : MeasurableSet A) :
    MeasurableSet (firstEvent e A) := by
  unfold firstEvent
  simp only [Set.ofPred_and,Set.ofPred_forall]
  exact (MeasurableSet.iInter fun i => measurableSet_le measurable_const
    (measurable_pi_apply i)).inter (h.preimage (measurable_fst.comp (splitAt e).measurable))

lemma finishMeas (m : ℕ) (t : ℝ) : MeasurableSet (finishSet m t) := by
  have c : Measurable (totalGap (n:=m)) := by unfold totalGap;fun_prop
  change MeasurableSet {x : Times m | (∀ i, 0 ≤ x i) ∧ totalGap x ∈ Set.Icc (t-1) t}
  simp only [Set.ofPred_and,Set.ofPred_forall]
  exact (MeasurableSet.iInter fun i => measurableSet_le measurable_const
    (measurable_pi_apply i)).inter (measurableSet_Icc.preimage c)

def penalty (v a : ℝ) := 2*v + 4 / lossRate v a

lemma oneBlock (e : Split r s (m+1)) (hv : 0 < v) (ha : 0 < a) (ne : v*a ≠ 1)
    (t D : ℝ) :
    (∫ x in firstEvent e (failure r v a D) ∩ finishSet (m+1) t, iidWeight v x) * √(m:ℝ) ≤
      penalty v a * exp (-slack v a*D) * exp (-(lossRate v a/2)*r) := by
  have q := (decayRate hv ha ne).1
  let A := failure r v a D
  have pos (x) (hx : x ∈ A) : ∀ i, 0 ≤ x i := hx.1
  have ma : MeasurableSet A := failureMeas
  have int := iidInt hv pos
  have b := deviation hv ha ma pos (D:=D) (fun x hx => hx.2)
  let z := lossRate v a / 2 * r
  have zp : 0 ≤ z := by unfold z;positivity
  have price : 0 < penalty v a := by unfold penalty;positivity
  have ratio : exp (-slack v a*D - lossRate v a*r) =
      exp (-slack v a*D) * exp (-(lossRate v a/2)*r) * exp (-z) := by
    rw [←exp_add,←exp_add];congr 1;unfold z;ring
  rw [ratio] at b
  rw [mul_assoc (penalty v a)]
  have cost (u : ℝ) (hu : 0 ≤ u) (ok : exp (-z)*u ≤ penalty v a) :
      (∫ x in A, iidWeight v x) * u ≤
        penalty v a * (exp (-slack v a*D) * exp (-(lossRate v a/2)*r)) := by
    refine (mul_le_mul_of_nonneg_right b hu).trans ?_
    rw [mul_assoc,mul_comm (penalty v a)]
    exact mul_le_mul_of_nonneg_left ok (by positivity)
  by_cases big : m ≤ 2*r
  · have first : ∫ x in firstEvent e A ∩ finishSet (m+1) t, iidWeight v x ≤
        ∫ x in A, iidWeight v x := by
      rw [← firstCost e hv ma pos]
      exact setIntegral_mono_set (iidInt hv (fun x hx => hx.1))
        (ae_of_all _ fun x => prod_nonneg fun i _ => mul_nonneg hv.le (exp_pos _).le)
        (ae_of_all _ fun _ h => h.1)
    refine (mul_le_mul_of_nonneg_right first (sqrt_nonneg _)).trans
      (cost _ (sqrt_nonneg _) ?_)
    have sq : √(m:ℝ) ≤ 2*r := by
      apply sqrt_le_iff.mpr
      refine ⟨by positivity,?_⟩
      exact_mod_cast (show m ≤ (2*r)^2 by nlinarith)
    have loss : exp (-z)*√(m:ℝ) ≤ 4/lossRate v a := by
      rw [exp_neg,inv_mul_eq_div,div_le_iff₀ (exp_pos _),div_mul_eq_mul_div,le_div_iff₀ q]
      have w := add_one_le_exp z
      unfold z at *
      nlinarith only [w,mul_le_mul_of_nonneg_right sq q.le]
    exact loss.trans (le_add_of_nonneg_left (by positivity))
  have sz : r+s = m+1 := by simpa using Fintype.card_congr e
  cases s with
  | zero => omega
  | succ k =>
    have hk : 0 < k := by omega
    rw [firstFinish e _ _ ma pos]
    have h := bridgeUpper ma pos int hk hv t
    refine (mul_le_mul_of_nonneg_right h (sqrt_nonneg _)).trans ?_
    rw [mul_assoc]
    apply cost _ (by positivity)
    have sm : √(m:ℝ) ≤ 2 * √(k:ℝ) := by
      have c : (m:ℝ) ≤ 2*k := by exact_mod_cast (show m ≤ 2*k by omega)
      apply sqrt_le_iff.mpr
      exact ⟨by positivity,by nlinarith [sq_sqrt (Nat.cast_nonneg (α:=ℝ) k)]⟩
    refine (mul_le_of_le_one_left (by positivity) (exp_le_one_iff.mpr (neg_nonpos.mpr zp))).trans ?_
    refine (mul_le_mul_of_nonneg_left sm (by positivity : 0 ≤ v/√(k:ℝ))).trans ?_
    unfold penalty
    rw [←mul_assoc,mul_right_comm,div_mul_cancel₀ _ (by positivity)]
    linarith [show 0 < 4/lossRate v a by positivity]
end
end TripleCount
#print axioms TripleCount.oneBlock
