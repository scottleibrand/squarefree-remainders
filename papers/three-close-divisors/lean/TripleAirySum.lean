import TripleDeterministic
namespace TripleCount
open Real MeasureTheory Finset
noncomputable section

/-- Extend the curved intensity constantly to the left for crossing cells. -/
def curveFee (v x : ℝ) :=
  let y := max ((3:ℝ)/2) x
  1 / (centre v * y * (y-1) * (flatBend x)^2)

def curvePrice (v x : ℝ) :=
  AiryODE.energy ((flatBend x)^2) (curveFee v x)

def curveIntegral (v : ℝ) := ∫ x in (3:ℝ)/2..TripleEntropy.join v, curvePrice v x
def airyCost (v : ℝ) := centre v * curveIntegral v

lemma curveCont {v : ℝ} (pc : 0 < centre v) : Continuous (curvePrice v) := by
  have s : Continuous (curveFee v) := by
    let g := fun x : ℝ => max ((3:ℝ)/2) x
    have m : Continuous g := by unfold g;fun_prop
    refine continuous_const.div (((continuous_const.mul m).mul
      (m.sub continuous_const)).mul (bendCont.pow 2)) ?_
    intro x
    have a : 3/2 ≤ g x := le_max_left _ _
    have hp := bendPos x
    change centre v * g x * (g x-1) * (flatBend x)^2 ≠ 0
    have b : 0 < g x := by linarith
    have e : 0 < g x-1 := by linarith
    positivity
  unfold curvePrice AiryODE.energy AiryODE.root3
  have b := bendCont
  fun_prop

lemma curveNN (v x : ℝ) : 0 ≤ curvePrice v x := by
  have q := AiryODE.z_neg
  unfold curvePrice AiryODE.energy AiryODE.root3
  exact mul_nonneg (neg_nonneg.mpr q.le) (Real.rpow_nonneg (by positivity) _)

theorem sumCells {f : ℝ → ℝ} (cf : Continuous f) {K : ℕ} (pk : 0 < K)
    (m n : ℕ) (p : ℕ → ℝ) (δ : ℝ)
    (cost : ∀ i, m ≤ i → i < m+n → ∀ x ∈ Set.Icc (node K i) (node K (i+1)),
      p i ≤ f x + δ) :
    (∑ i ∈ range n, p (m+i)) ≤
      (K:ℝ) * (∫ x in node K m..node K (m+n), f x) + n*δ := by
  have k : (0:ℝ) < K := by positivity
  induction n with
  | zero => simp
  | succ n ih =>
    have a : node K (m+n) ≤ node K (m+n+1) := by unfold node;exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.le_succ _)) k.le
    have e := intervalIntegral.integral_mono_on (μ:=MeasureTheory.volume) a
      intervalIntegrable_const (cf.intervalIntegrable _ _)
      (f:=fun _ => p (m+n)-δ) (fun x hx => sub_le_iff_le_add.mpr
        (cost (m+n) (by omega) (by omega) x hx))
    rw [intervalIntegral.integral_const,smul_eq_mul] at e
    have w : (K:ℝ)*(node K (m+n+1)-node K (m+n)) = 1 := by
      unfold node;push_cast;field_simp;ring
    have s := mul_le_mul_of_nonneg_left e k.le
    rw [←mul_assoc,w,one_mul] at s
    rw [sum_range_succ,Nat.add_succ,Nat.cast_succ,
      ←intervalIntegral.integral_add_adjacent_intervals (b:=node K (m+n))
        (cf.intervalIntegrable _ _) (cf.intervalIntegrable _ _)]
    linarith only [s, ih (fun i l u => cost i l (by omega))]
end
end TripleCount
#print axioms TripleCount.curveCont
#print axioms TripleCount.sumCells
