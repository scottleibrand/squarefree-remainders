import TripleSmoothProof
namespace TripleCount.Occupation
open Real MeasureTheory Tangent Finset
noncomputable section

lemma boundaryStep (d : ℕ → ℝ) (i : ℕ) :
    boundary d (i+1) = boundary d i + d (i+1) := Finset.sum_range_succ _ _

lemma supports {d : ℕ → ℝ} (anti : Antitone d) (i j : ℕ) :
    boundary d j ≤ boundary d i + (j-i:ℝ)*d i := by
  rcases le_total i j with h|h
  · induction j,h using Nat.le_induction with
    | base => simp
    | succ j hj ih =>
      rw [boundaryStep,Nat.cast_succ]
      linarith only [ih,anti (Nat.le_succ_of_le hj)]
  · induction h using Nat.decreasingInduction with
    | self => simp
    | of_succ j hj ih =>
      rw [boundaryStep,Nat.cast_succ] at ih
      linarith only [ih,anti (show j+1 ≤ i from hj)]

theorem concaveBarrier {v : ℝ} {d : ℕ → ℝ} (hv : v ∈ Set.Ioo (1/log 3) 1)
    (anti : Antitone d) (floor : ∀ i, 1 ≤ v*d i) (ceil : ∀ i, d i ≤ 4) :
    Barrier v (1/8) (boundary d) := by
  have g := TripleEntropy.gp0
  have vp : 0 < v := lt_trans (by positivity : 0 < 1/log 3) hv.1
  have pd (i) : 0 < d i := by
    by_contra! z
    linarith [floor i,mul_nonpos_of_nonneg_of_nonpos vp.le z]
  refine ⟨by norm_num,hv.2.le,monotone_nat_of_le_succ ?_,?_⟩
  · intro i
    rw [boundaryStep]
    exact le_add_of_nonneg_right (pd _).le
  · intro i
    refine ⟨(d i)⁻¹,?_,?_,fun j => ?_⟩
    · rw [←one_div,le_div_iff₀ (pd i)]
      linarith [ceil i]
    · rw [←one_div,div_le_iff₀ (pd i)]
      exact floor i
    · rw [inv_inv]
      exact supports anti i j

theorem fixedVisits {v : ℝ} {d : ℕ → ℝ} (hv : v ∈ Set.Ioo (1/log 3) 1)
    (anti : Antitone d) (floor : ∀ i, 1 ≤ v*d i) (ceil : ∀ i, d i ≤ 4)
    {r : ℕ} (hr : 0 < r) (last : (d r)⁻¹ = v) {H : ℝ} (ph : 1 ≤ H) :
    let A := paths d r (Set.Icc H (2*H))
    (∫ x in A, charged d x * visits d x) ≤
      visitLoss v (1/8) * weightIntegral d A := by
  have gap : 1/8 < v := lt_trans (b:=1/log 3)
    ((lt_div_iff₀ TripleEntropy.gp0).mpr (by linarith [log_three_lt_d9])) hv.1
  cases r with
  | zero => omega
  | succ n =>
    exact lowerVisits (n:=n) (concaveBarrier hv anti floor ceil) (by norm_num)
      gap (fun i _ => floor i) last ph

end
end TripleCount.Occupation
#print axioms TripleCount.Occupation.fixedVisits
