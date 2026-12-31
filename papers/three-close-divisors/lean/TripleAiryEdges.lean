import TripleAirySum
namespace TripleCount
open Real TripleEntropy
noncomputable section

/-- Stop just before the first potentially charged arrival. -/
def straightEnd (K : ℕ) := 3*K/2-1

lemma straightRange (K : ℕ) :
    (K:ℝ)*(3/2)-2 ≤ straightEnd K ∧ (straightEnd K:ℝ) ≤ (K:ℝ)*(3/2) := by
  have a : 3*K ≤ 2*straightEnd K+4 := by unfold straightEnd;omega
  have b : 2*straightEnd K ≤ 3*K := by unfold straightEnd;omega
  have c : 3*(K:ℝ) ≤ 2*straightEnd K+4 := by exact_mod_cast a
  have d : 2*(straightEnd K:ℝ) ≤ 3*K := by exact_mod_cast b
  constructor <;> linarith

lemma constantPrice (v : ℝ) {x : ℝ} (h : x ≤ 3/2) :
    curvePrice v x = curvePrice v (3/2) := by
  simp only [curvePrice,curveFee,flatBend,max_eq_left h,max_self]

theorem edgeCells {v : ℝ} {K : ℕ} (hv : v ∈ Set.Ioo (1/log 3) 1)
    (eq : equation v = 0) (hk : 0 < K) :
    (K:ℝ) * (∫ x in node K (straightEnd K)..node K (bendIndex v K), curvePrice v x)
      ≤ K*curveIntegral v + 2 * curvePrice v (3/2) := by
  have g := gp0
  have vp : 0 < v := lt_trans (by positivity : 0 < 1/log 3) hv.1
  have c := curveCont (centreRange hv eq).2.1
  have pk : (0:ℝ) < K := by positivity
  have stop := lastNode vp K hk
  have a := straightRange K
  have e : node K (straightEnd K) ≤ 3/2 := (div_le_iff₀ pk).mpr (by linarith [a.2])
  have flat : (∫ x in node K (straightEnd K)..(3:ℝ)/2, curvePrice v x) =
      ∫ _ in node K (straightEnd K)..(3:ℝ)/2, curvePrice v (3/2) := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le e] at hx
    exact constantPrice v hx.2
  rw [intervalIntegral.integral_const,smul_eq_mul] at flat
  have positive := intervalIntegral.integral_nonneg (μ:=MeasureTheory.volume) stop
    (fun x _ => curveNN v x)
  have w : (K:ℝ)*(3/2-node K (straightEnd K)) ≤ 2 := by
    rw [mul_sub,node,mul_div_cancel₀ _ pk.ne'];linarith [a.1]
  have z := intervalIntegral.integral_add_adjacent_intervals
    (c.intervalIntegrable (node K (straightEnd K)) (node K (bendIndex v K)))
    (c.intervalIntegrable _ (TripleEntropy.join v)) (μ:=MeasureTheory.volume)
  rw [← intervalIntegral.integral_add_adjacent_intervals (b:=(3:ℝ)/2) (c:=TripleEntropy.join v) (a:=node K (straightEnd K))
    (c.intervalIntegrable _ _) (c.intervalIntegrable _ _),flat] at z
  unfold curveIntegral
  linarith only [mul_le_mul_of_nonneg_left (show
    (∫ x in node K (straightEnd K)..node K (bendIndex v K), curvePrice v x)
    ≤ (3/2 - node K (straightEnd K))*curvePrice v (3/2) +
       ∫ x in (3:ℝ)/2..TripleEntropy.join v, curvePrice v x by linarith only [positive,z]) pk.le,
    mul_le_mul_of_nonneg_right w (curveNN v (3/2))]
end
end TripleCount
#print axioms TripleCount.straightRange
#print axioms TripleCount.edgeCells
