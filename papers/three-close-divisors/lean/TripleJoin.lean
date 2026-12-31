import TripleFibres
namespace TripleCount
open MeasureTheory Real Finset
open scoped ENNReal
noncomputable section
variable {r k n N : ℕ} {v t w : ℝ} {d : ℕ → ℝ}

lemma proposalPos (hd : ∀ i < r, 0 < d i) (x : Times r) :
    0 ≤ proposal d (gaps x) r :=
  prod_nonneg fun i hi => mul_nonneg (inv_nonneg.mpr (hd i (mem_range.mp hi)).le)
    (exp_pos _).le

def prefixCost (v t : ℝ) (d : ℕ → ℝ) (r k : ℕ) :=
  tiltCost v t d r - k*log v - v

theorem spliceRatio (hv : 0 < v) (hd : ∀ i < r, 0 < d i) (last : (d r)⁻¹ = v)
    (x : Times r) (y : Times k) (finish : t-totalGap x-1 ≤ totalGap y) :
    exp (prefixCost v t d r k) * charged d x * iidWeight v y ≤ exp (-t) := by
  have a := clockRatio hv t r d (gaps x) (walk d x) hd last (by simp [walk])
    (fun i _ => by rw [walk,walk,sum_range_succ];ring)
  rw [show (∑ i ∈ range r, gaps x i) = totalGap x from fullTime x] at a
  have b : v^k = exp (k*log v) := by rw [exp_nat_mul,exp_log hv]
  rw [a,charged,iidEq,b]
  calc
    _ = proposal d (gaps x) r * exp (prefixCost v t d r k + charge d (walk d x) r +
          k*log v + -(v*totalGap y)) := by simp only [exp_add];ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (proposalPos hd x)
      apply exp_le_exp.mpr
      unfold prefixCost
      nlinarith only [mul_le_mul_of_nonneg_left finish hv.le]

theorem spliceMass (hv : 0 < v) (hd : ∀ i < r, 0 < d i) (last : (d r)⁻¹ = v)
    (h : r+k=n) {A : Set (Times r)} (ha : MeasurableSet A) {p : ℝ} (pp : 0 ≤ p)
    (tail : ∀ x ∈ A, ∃ E : Set (Times k), MeasurableSet E ∧
      E ⊆ finishSet k (duration N-totalGap x) ∧
      (∀ y ∈ E, Track N w (arrivals (start N) (join h x y))) ∧
      p ≤ ∫ y in E, iidWeight v y) :
    exp (prefixCost v (duration N) d r k) * weightIntegral d A * p ≤
      exp (-duration N) * pathVolume N w n := by
  unfold weightIntegral
  rw [←integral_const_mul,←integral_mul_const]
  have pos (x : Times r) : 0 ≤ exp (prefixCost v (duration N) d r k) * charged d x :=
    mul_nonneg (exp_pos _).le (mul_nonneg (proposalPos hd x) (exp_pos _).le)
  refine joinVolume h (exp_pos _).le ha (fun x => mul_nonneg (pos x) pp) ?_
  intro x hx
  obtain ⟨E,me,fin,good,low⟩ := tail x hx
  refine ⟨E,me,good,(mul_le_mul_of_nonneg_left low (pos x)).trans ?_⟩
  have bound : E ⊆ Set.Icc 0 (fun _ => duration N-totalGap x) := by
    intro y hy
    have a := fin hy
    exact ⟨a.1,fun i => (single_le_sum (f:=y) (fun j _ => a.1 j) (mem_univ i)).trans a.2.2⟩
  have : IsFiniteMeasure (MeasureTheory.volume.restrict E) :=
    ⟨by rw [Measure.restrict_apply_univ];exact (measure_mono bound).trans_lt isCompact_Icc.measure_lt_top⟩
  rw [←integral_const_mul]
  refine integral_mono_of_nonneg (ae_of_all _ fun y => mul_nonneg (pos x)
    (prod_nonneg fun i _ => mul_nonneg hv.le (exp_pos _).le)) (integrable_const _) ?_
  filter_upwards [ae_restrict_mem me] with y hy
  exact spliceRatio hv hd last x y (fin hy).2.1
end
end TripleCount
#print axioms TripleCount.spliceRatio
#print axioms TripleCount.spliceMass
