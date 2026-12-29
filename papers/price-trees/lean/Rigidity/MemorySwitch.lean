import Rigidity.MemoryYoung

/-! Time is measured from the last stage of the chronology. A vertex
has negative score until its last child is deleted, then positive
score until its own deletion. Zero-duration stages are allowed. -/
namespace Rigidity
open Finset Real Filter
open scoped Classical Topology
noncomputable section

variable {e x y z : ℝ} {n m : ℕ}

variable {t f : ℕ → ℝ}

theorem memory_adj_sum (he : 0 < e) (ht : Monotone t) (hz : t 0 = 0)
    (hn : m ≤ n) (hl : ∀ i < m, f i ≤ -(1/10))
    (hu : ∀ i, m ≤ i → i < n → 39/1000 ≤ f i) :
    39/1000 * memoryAdj e (t m) (t n) - 139/1000 * memoryAdj e (t m) (t m) ≤
      ∑ i ∈ range n, (memoryAdj e (t m) (t (i+1)) - memoryAdj e (t m) (t i)) * f i := by
  let a (i) := memoryAdj e (t m) (t i)
  have h0 (i) : 0 ≤ t i := hz ▸ ht (Nat.zero_le i)
  have h₁ : ∑ i ∈ range m, (a (i+1)-a i)*(-(1/10)) ≤
      ∑ i ∈ range m, (a (i+1)-a i)*f i := by
    apply sum_le_sum
    intro i hi
    rw [mem_range] at hi
    exact mul_le_mul_of_nonpos_left (hl i hi) (sub_nonpos.mpr
      (memoryAdj_down he (h0 _) (ht (Nat.le_succ _)) (ht hi)))
  have h₂ : ∑ i ∈ Ico m n, (a (i+1)-a i)*(39/1000) ≤
      ∑ i ∈ Ico m n, (a (i+1)-a i)*f i := by
    apply sum_le_sum
    intro i hi
    obtain ⟨hmi,hin⟩ := mem_Ico.mp hi
    exact mul_le_mul_of_nonneg_left (hu i hmi hin) (sub_nonneg.mpr
      (memoryAdj_up he (h0 _) (ht hmi) (ht (Nat.le_succ _))))
  rw [←sum_mul,sum_range_sub] at h₁
  have hS : ∑ i ∈ Ico m n, (a (i+1)-a i) = a n-a m := by
    have h := sum_range_add_sum_Ico (fun i => a (i+1)-a i) hn
    rw [sum_range_sub,sum_range_sub] at h
    linarith
  rw [←sum_mul,hS] at h₂
  have ha : a 0 = 0 := by simp [a,memoryAdj,hz,memory_power_zero he]
  rw [←sum_range_add_sum_Ico _ hn]
  apply le_trans _ (add_le_add h₁ h₂)
  change 39/1000*a n - 139/1000*a m ≤ _
  rw [ha]
  linarith

theorem memory_gain (he : 0 < e) (he' : e ≤ 1/1000000) (hx : 0 ≤ x) (hy : 1 ≤ y) :
    1 ≤ (1+100*memorySlope e x)*(1-2*e*y) +
      100*(39/1000 * memoryAdj e x y - 139/1000 * memoryAdj e x x) := by
  have hy' : 0 ≤ y := zero_le_one.trans hy
  have h := memory_young he he' hx hy'
  have ht : y ≤ memoryPower e y := by
    simpa only [memoryPower,rpow_one] using rpow_le_rpow_of_exponent_le hy (show (1:ℝ) ≤ 1+42*e by linarith)
  unfold memoryAdj
  rw [memory_slope_mul hx he]
  linarith only [h,memory_slope_nonneg hx he,mul_le_mul_of_nonneg_left ht he.le]

theorem memory_switch (he : 0 < e) (he' : e ≤ 1/1000000) (ht : Monotone t)
    (hz : t 0 = 0) (hn : m ≤ n) (hl : ∀ i < m, f i ≤ -(1/10))
    (hu : ∀ i, m ≤ i → i < n → 39/1000 ≤ f i)
    (hf : ∀ i < n, f i + 2*e ≤ 1)
    (hp : 1 ≤ ∑ i ∈ range n, (t (i+1)-t i)*(f i+2*e)) :
    1 ≤ ∑ i ∈ range n, (memoryClock e (t (i+1))-memoryClock e (t i))*f i := by
  have hx : 0 ≤ t m := hz ▸ ht (Nat.zero_le m)
  have hs : ∑ i ∈ range n, (t (i+1)-t i) = t n := by rw [sum_range_sub,hz,sub_zero]
  have hy : 1 ≤ t n := by
    rw [←hs]
    apply hp.trans
    exact sum_le_sum fun i hi => mul_le_of_le_one_right (sub_nonneg.mpr
      (ht (Nat.le_succ _))) (hf _ (mem_range.mp hi))
  have hp' : 1-2*e*t n ≤ ∑ i ∈ range n, (t (i+1)-t i)*f i := by
    simp only [mul_add,sum_add_distrib,←sum_mul,hs] at hp
    linarith
  have h := memory_gain he he' hx hy
  refine h.trans ((add_le_add (mul_le_mul_of_nonneg_left hp'
    (by have := memory_slope_nonneg hx he; positivity))
    (mul_le_mul_of_nonneg_left (memory_adj_sum he ht hz hn hl hu)
      (by norm_num : (0:ℝ) ≤ 100))).trans_eq ?_)
  rw [mul_sum,mul_sum,←sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  unfold memoryAdj memoryClock
  ring

end
end Rigidity
