import TripleJoinHeight
namespace TripleCount
open Real TripleEntropy Set
noncomputable section

def areaToJoin (v : ℝ) := ∫ s in (0:ℝ)..TripleEntropy.join v, flatBend s
def drift (v : ℝ) := v * areaToJoin v - TripleEntropy.join v + log (3/2) / log 3
def centre (v : ℝ) := (v-1/log 3) / drift v

variable {v : ℝ}

lemma belowBend (hv : v ∈ Ioo (1/log 3) 1) (eq : equation v = 0)
    {x : ℝ} (h : x ≤ TripleEntropy.join v) : 1/v ≤ flatBend x := by
  have g := gp0
  have vp : 0 < v := lt_trans (by positivity : 0 < 1/log 3) hv.1
  have j : 3/2 < TripleEntropy.join v := (join_range vp eq).1
  rw [←TripleEntropy.top vp,flatBend]
  let y := max ((3:ℝ)/2) x
  have hy : 3/2 ≤ y := le_max_left _ _
  have lo : 0 < y-1 := by linarith
  have jpos : 0 < TripleEntropy.join v-1 := by linarith
  apply log_le_log (div_pos (show 0 < TripleEntropy.join v by linarith) jpos)
  rw [div_le_div_iff₀ jpos lo]
  change _ ≤ y * _
  have up : y ≤ TripleEntropy.join v := max_le j.le h
  unfold y at *
  linarith

theorem areaError (hv : v ∈ Ioo (1/log 3) 1) {K : ℕ} (hk : 0 < K) :
    let r := bendIndex v K
    0 ≤ (K:ℝ)*areaToJoin v - meanSum (reference K) r ∧
    (K:ℝ)*areaToJoin v - meanSum (reference K) r ≤ log 3 := by
  intro r
  have g := gp0
  have vp : 0 < v := lt_trans (by positivity : 0 < 1/log 3) hv.1
  have pk : (0:ℝ) < K := by positivity
  have a : node K r ≤ TripleEntropy.join v := lastNode vp K hk
  have q : (K:ℝ)*TripleEntropy.join v < r+1 := by
    rw [hingeJoin,mul_one_div];exact Nat.lt_floor_add_one _
  have w : (K:ℝ)*(TripleEntropy.join v-node K r) ≤ 1 := by
    rw [mul_sub,node,mul_div_cancel₀ _ pk.ne'];linarith
  rw [refSum,areaToJoin,←intervalIntegral.integral_add_adjacent_intervals (b:=node K r)
    (bendCont.intervalIntegrable _ _) (bendCont.intervalIntegrable _ _),mul_add,add_sub_cancel_left]
  refine ⟨mul_nonneg pk.le (intervalIntegral.integral_nonneg a (fun x _ => (bendPos x).le)),?_⟩
  have b := intervalIntegral.integral_mono_on (μ:=MeasureTheory.volume) a
    (bendCont.intervalIntegrable _ _) intervalIntegrable_const (fun x _ => flatCeiling x)
  rw [intervalIntegral.integral_const,smul_eq_mul] at b
  linarith only [mul_le_mul_of_nonneg_left b pk.le,mul_le_mul_of_nonneg_right w g.le]
end
end TripleCount
#print axioms TripleCount.belowBend
#print axioms TripleCount.areaError
