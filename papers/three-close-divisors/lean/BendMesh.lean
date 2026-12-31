import BendChart
import TripleMeshArea
namespace TripleBend
open Real TripleCount TripleEntropy Set MeasureTheory Finset
noncomputable section
variable {v : ℝ}

lemma energyAnti (h : RootRate v) {x y : ℝ} (xy : x ≤ y) (ny : y ≤ TripleEntropy.join v) :
    energy v y ≤ energy v x := by
  have p := h.pos
  have b := flatAnti ny
  rw [h.lastBend] at b
  have u : 1 ≤ v*flatBend y := by
    rw [mul_comm]
    exact (div_le_iff₀ p).mp b
  exact expensive u (mul_le_mul_of_nonneg_left (flatAnti xy) p.le)

lemma energyPay (h : RootRate v) {x : ℝ} (hx : x ≤ TripleEntropy.join v) :
    energy v x ≤ 2 := by
  have r := flatAnti hx
  rw [h.lastBend,div_le_iff₀ h.pos,mul_comm] at r
  have b : 1 ≤ v*flatBend x := r
  have u := mul_le_of_le_one_left (bendPos x).le h.range.2.le
  unfold energy loss
  linarith [log_nonneg b,flatCeiling x,log_three_lt_d9]

lemma shortEnergy (h : RootRate v) {K : ℕ} (hk : 0 < K) :
    (K:ℝ)*(∫ x in node K (bendIndex v K)..TripleEntropy.join v, energy v x) ≤ 2 := by
  have p := lastNode h.pos K hk
  have u := intervalIntegral.integral_mono_on (μ:=volume) p
    ((energyCont h.pos).intervalIntegrable _ _) (intervalIntegrable_const (c:=(2:ℝ)))
    (fun _ r => energyPay h r.2)
  apply (mul_le_mul_of_nonneg_left u (Nat.cast_nonneg _)).trans
  have a : (K:ℝ)*TripleEntropy.join v < bendIndex v K+1 := by
    rw [hingeJoin,mul_one_div];exact Nat.lt_floor_add_one _
  have k : (K:ℝ) * node K (bendIndex v K) = bendIndex v K := by
    unfold node
    have : 0 < (K:ℝ) := by positivity
    field_simp
  rw [intervalIntegral.integral_const,smul_eq_mul]
  linarith only [a,k]

theorem costLower (h : RootRate v) (K : ℕ) :
    K*profile v ≤ AiryClock.cost v (rates v K) (bendIndex v K) + 2 := by
  by_cases hk : 0 < K
  · let J := bendIndex v K
    have r (i : ℕ) (hi : i ∈ range J) : (K:ℝ) *
        (∫ x in node K i..node K (i+1), energy v x) ≤
        AiryClock.entropy v (rates v K i) := by
      have u : i < bendIndex v K := mem_range.mp hi
      have z := (nodeMono K (show i+1 ≤ bendIndex v K from u)).trans (lastNode h.pos _ hk)
      refine (leftCell hk i (energyCont h.pos) (fun x hx =>
        energyAnti h hx.1 (hx.2.trans z))).trans_eq ?_
      simp [AiryClock.entropy,rates,u,energy,loss]
    have a := sum_le_sum r
    rw [←mul_sum,intervalIntegral.sum_integral_adjacent_intervals (a:=node K)
      (fun i _ => (energyCont h.pos).intervalIntegrable _ _),
      show node K 0=0 by simp [node]] at a
    rw [←energyProfile h.pos h.eq,←intervalIntegral.integral_add_adjacent_intervals
      (b:=node K J) ((energyCont h.pos).intervalIntegrable _ _)
      ((energyCont h.pos).intervalIntegrable _ _),mul_add]
    exact add_le_add a (shortEnergy h hk)
  simp [Nat.eq_zero_of_not_pos hk,bendZero,AiryClock.cost]

end
end TripleBend
#print axioms TripleBend.costLower
