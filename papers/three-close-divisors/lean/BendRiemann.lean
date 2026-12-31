import BendRates
namespace TripleBend
open TripleCount TripleEntropy Real Finset MeasureTheory Set
noncomputable section

lemma nodeLen {K : ℕ} (hp : 0 < K) (i : ℕ) :
    (K:ℝ)*(node K (i+1)-node K i)=1 := by
  have p : 0 < (K:ℝ) := by positivity
  unfold node;push_cast;field_simp;ring

lemma leftCell {K : ℕ} (hp : 0 < K) (i : ℕ) {f : ℝ → ℝ}
    (c : Continuous f) (a : ∀ x ∈ Icc (node K i) (node K (i+1)), f x ≤ f (node K i)) :
    K*(∫ x in node K i..node K (i+1), f x) ≤ f (node K i) := by
  have r := intervalIntegral.integral_mono_on (μ:=volume) (nodeMono K (Nat.le_succ i))
    (c.intervalIntegrable _ _) (intervalIntegrable_const (c:=f (node K i))) a
  apply (mul_le_mul_of_nonneg_left r (Nat.cast_nonneg K)).trans_eq
  rw [intervalIntegral.integral_const,smul_eq_mul,←mul_assoc,nodeLen hp,one_mul]

lemma eachMean {K : ℕ} (hp : 0 < K) (i : ℕ) :
    flatBend (node K (i+1)) ≤ reference K i ∧ reference K i ≤ flatBend (node K i) := by
  have r := intervalIntegral.integral_mono_on (μ:=volume) (nodeMono K (Nat.le_succ i))
    (intervalIntegrable_const (c:=flatBend (node K (i+1))))
    (bendCont.intervalIntegrable _ _) (fun x hx => flatAnti hx.2)
  have u := mul_le_mul_of_nonneg_left r (Nat.cast_nonneg K)
  rw [intervalIntegral.integral_const,smul_eq_mul,←mul_assoc,nodeLen hp,one_mul] at u
  exact ⟨u,leftCell hp i bendCont (fun _ h => flatAnti h.1)⟩

theorem compareMeans (v : ℝ) {K : ℕ} (hk : 0 < K) {i : ℕ} (hi : i ≤ bendIndex v K) :
    meanSum (reference K) i ≤ level (rates v K) 0 i ∧
    level (rates v K) 0 i ≤ meanSum (reference K) i + log 3 := by
  let f := fun j => flatBend (node K j)
  have e : level (rates v K) 0 i = ∑ j ∈ range i, f j := by
    rw [level,sub_zero]
    refine sum_congr rfl fun j hj => ?_
    simp [rates,(mem_range.mp hj).trans_le hi,f]
  rw [e,meanSum]
  refine ⟨sum_le_sum fun j _ => (eachMean hk j).2,?_⟩
  have b := sum_le_sum (s:=range i) fun j _ => (eachMean hk j).1
  change ∑ j ∈ range i, f (j+1) ≤ _ at b
  have d := sum_range_sub f i
  rw [sum_sub_distrib] at d
  have y : f 0 ≤ log 3 := flatCeiling _
  have u : 0 < f i := bendPos _
  linarith only [d,y,u,b]

end
end TripleBend
#print axioms TripleBend.compareMeans
