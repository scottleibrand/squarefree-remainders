import RepresentationPeriod

namespace Representation
open Finset Real Filter Spread Spread.Binary ShiftGap ShiftGap.Rankin ShiftGap.Orders PairBound
open scoped Classical
noncomputable section
variable {q r m k j B D L n a b R T X : ℕ} {δ η ε C : ℝ} {S : Finset ℕ} {w : List ℕ}

/-! Trimming to the previous complete period loses a small fraction
of tuples. Normalize only after bounding both errors. -/

lemma model_eq (B T k n : ℕ) : model B T k n = total T k (safe B n)/(T:ℝ)^k := by
  rw [model,total,flag_sum,size]

lemma actual_eq (k n : ℕ) :
    actual k n = total (Nat.log 2 n) k (represents n)/(Nat.log 2 n:ℝ)^k := by
  rw [actual,total,flag_sum,size]

lemma model_range (tp : 0 < T) (B k n : ℕ) :
    0 ≤ model B T k n ∧ model B T k n ≤ 1 := by
  rw [model_eq]
  exact ⟨div_nonneg (total_low ..) (by positivity),
    (div_le_one (by positivity)).mpr (total_high ..)⟩

lemma full_cycle (h : cycle B T) (dv : T ∣ L) (k n : ℕ) :
    total L k (safe B n) = model B T k n * (L:ℝ)^k := by
  obtain ⟨a,rfl⟩ := dv
  rw [rescale h a k _ (is_local B n),model_eq,Nat.cast_mul,mul_pow]
  have := h.1
  field_simp

theorem independent (h : cycle B T) (g : cycle B L) (k n : ℕ) :
    model B T k n = model B L k n := by
  have hp := mul_pos h.1 g.1
  apply mul_right_cancel₀ (by positivity : ((T*L:ℕ):ℝ)^k ≠ 0)
  rw [← full_cycle h (dvd_mul_right ..),← full_cycle g (dvd_mul_left ..)]

lemma cutoff_cost (hp : 0 < a) (small : (k:ℝ)*(a-L:ℝ) ≤ δ*a) :
    (a:ℝ)^k - (L:ℝ)^k ≤ δ*(a:ℝ)^k := by
  have ap : (0:ℝ) < a := by positivity
  have h : -2 ≤ -(((a:ℝ)-L)/a) := by rw [le_neg,div_le_iff₀ ap];linarith [Nat.cast_nonneg (α:=ℝ) L]
  have t := one_add_mul_le_pow h k
  rw [show 1 + -(((a:ℝ)-L)/a) = L/(a:ℝ) by field_simp;ring,div_pow] at t
  have s : (1:ℝ)-δ ≤ 1 + (k:ℝ) * -(((a:ℝ)-L)/a) := by
    rw [mul_neg,← mul_div_assoc]
    linarith only [(div_le_iff₀ ap).mpr small]
  linarith only [(le_div_iff₀ (by positivity)).mp (s.trans t)]

lemma normalize {A H P U : ℝ} (dp : 0 < δ) (hp : 0 < H) (le : U ≤ H)
    (low : 0 ≤ P) (up : P ≤ 1) (trim : H-U ≤ δ*H)
    (above : A ≤ P*U + (H-U)) (belowP : P*U ≤ A + 11*δ*U) :
    |A/H - P| ≤ 12*δ := by
  have gap := mul_le_mul_of_nonneg_left le low
  have cross := mul_le_mul_of_nonneg_right up (sub_nonneg.mpr le)
  have z := mul_le_mul_of_nonneg_left le dp.le
  rw [abs_le]
  constructor
  · rw [le_sub_iff_add_le,le_div_iff₀ hp]
    linarith
  rw [sub_le_iff_le_add,div_le_iff₀ hp]
  linarith [mul_pos dp hp]

end
end Representation
