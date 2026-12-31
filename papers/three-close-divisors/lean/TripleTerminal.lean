import TripleCurve
namespace TripleCount
open Filter Real MeasureTheory
noncomputable section

/-- The walk has m+1 gaps. For the application H is the cube root of
the global clock length and m is bounded below by a fixed fraction of it. -/
theorem terminalBridge {v a b ρ C δ : ℝ} (hv : 0 < v) (pa : 0 < a) (pb : 0 < b)
    (short : v*a < 1) (long : 1 < v*b) (curv : 0 < ρ) (hc : 0 ≤ C) (hd : 0 < δ) :
    ∃ c > (0:ℝ), ∃ D > (0:ℝ), ∀ᶠ H in atTop,
      ∀ m : ℕ, δ*H^3 ≤ m → ∀ t : ℝ, |v*t-m| ≤ C*√(m:ℝ) →
      ∃ E : Set (Times (m+1)), MeasurableSet E ∧ E ⊆ finishSet (m+1) t ∧
        (∀ x ∈ E, ∀ r ≤ m, curve v⁻¹ ρ H r ≤ partialTime x r) ∧
        (∀ x ∈ E, ∀ r, ∀ hr : r ≤ m+1, a*r-D ≤ reverseSum x hr ∧ reverseSum x hr ≤ b*r+D) ∧
        c ≤ (∫ x in E, iidWeight v x)*√(m:ℝ) := by
  let d := √ρ*v/2
  have dp : 0 < d := by unfold d;positivity
  have dr : 4*(d*v⁻¹)^2 ≤ ρ := by
    rw [show d*v⁻¹ = √ρ/2 by unfold d;field_simp]
    nlinarith [sq_sqrt curv.le]
  let M := C+v
  have mp : 0 < M := by unfold M;positivity
  obtain ⟨D,h,Dp⟩ := ((freeTail hv pa pb short long dp dr M).and
    (eventually_gt_atTop (0:ℝ))).exists
  refine ⟨_,tailPositive hv dp M,D,Dp,?_⟩
  filter_upwards [eventually_ge_atTop (2*d),eventually_ge_atTop (1:ℝ),
    eventually_ge_atTop (1/δ),eventually_ge_atTop (M^2/(d^2*δ))] with H hH h1 hi hM
  intro m hm t eps
  have Hp : 0 < H := by linarith
  have H2 := sq_nonneg H
  have hδ := (div_le_iff₀ hd).mp hi
  have one : 1 ≤ (m:ℝ) := by
    nlinarith only [hm,mul_le_mul_of_nonneg_right hδ H2,one_le_pow₀ h1 (n:=2)]
  have pm : 0 < (m:ℝ) := by linarith
  have root := sq_sqrt pm.le
  have p := sqrt_nonneg (m:ℝ)
  have q : 1 ≤ √(m:ℝ) := by nlinarith
  have z : M*H ≤ d*√(m:ℝ) := by
    have temp := (div_le_iff₀ (by positivity : 0 < d^2*δ)).mp hM
    have j : (M*H)^2 ≤ (d*√(m:ℝ))^2 := by
      rw [mul_pow d,root]
      nlinarith only [mul_le_mul_of_nonneg_right temp H2,
        mul_le_mul_of_nonneg_left hm (sq_nonneg d)]
    nlinarith [mul_nonneg dp.le p]
  have q1 : M*√(m:ℝ) ≤ m/2 := by
    have j : 2*M ≤ √(m:ℝ) := by
      apply le_of_mul_le_mul_left _ dp
      nlinarith [mul_le_mul_of_nonneg_left hH mp.le]
    nlinarith [mul_le_mul_of_nonneg_right j p]
  have q2 : H*(M*√(m:ℝ)) ≤ d*m := by
    nlinarith only [mul_le_mul_of_nonneg_right z p,congrArg (d*·) root]
  have close (y) (hy : y ∈ Set.Icc (t-1) t) : |v*y-m| ≤ M*√(m:ℝ) := by
    unfold M
    rw [abs_le] at eps ⊢
    constructor <;> nlinarith [hy.1,hy.2]
  have endpt := abs_le.mp (close (t-1) ⟨le_rfl,by linarith⟩)
  have ht : 1 < t := by nlinarith
  have pos : 0 < m := by exact_mod_cast pm
  refine h m pos H t (by linarith) ht (by linarith) ?_ ?_ ?_
  · intro y hy
    have j := pow_le_pow_left₀ (abs_nonneg _) (close y hy) 2
    rwa [sq_abs,mul_pow M,root] at j
  · apply le_of_mul_le_mul_left _ (mul_pos Hp hv)
    rw [show H*v*(m*(v⁻¹-d*v⁻¹/H)) = H*m-d*m by field_simp]
    nlinarith only [mul_le_mul_of_nonneg_left endpt.1 Hp.le,q2]
  · rw [←div_eq_mul_inv,le_div_iff₀ hv]
    nlinarith

end
end TripleCount
#print axioms TripleCount.terminalBridge
