import PowerSample

/-! Two losses in revealing a distinct prefix. Losing the two largest
exponents costs at most 3r/H. Insisting that the final j draws extend a
distinct prefix costs at most j(r+j)/H. The prefix itself may be long. -/
namespace PowerCounts
open Representation
noncomputable section
variable {H r j L : ℕ} {δ : ℝ}

lemma volume_mono (le : L ≤ H) (r : ℕ) : volume L r ≤ volume H r := by
  exact Nat.cast_le.mpr (Nat.descFactorial_le r le)

lemma lose_one (hp : 0 < H) (r : ℕ) :
    (volume H r - volume (H-1) r)*H = r*volume H r := by
  rcases H with _|h
  · omega
  have m : (h+1).descFactorial r * (h+1) =
      (h+1) * h.descFactorial r + r*(h+1).descFactorial r := by
    rw [Nat.descFactorial_mul_self,Nat.succ_descFactorial_succ]
  rw [Nat.add_sub_cancel,sub_mul,sub_eq_iff_eq_add]
  rw [mul_comm (volume h r),add_comm ((r:ℝ)*_)]
  unfold volume
  exact_mod_cast m

lemma lose_two (hp : 2 ≤ H) (small : (r:ℝ) ≤ δ*H) :
    volume H r - volume (H-2) r ≤ 3*δ*volume H r := by
  have x := lose_one (show 0 < H by omega) r
  have y := lose_one (show 0 < H-1 by omega) r
  rw [show H-1-1=H-2 by omega] at y
  have p : (H:ℝ) ≤ 2*((H-1:ℕ):ℝ) := by exact_mod_cast (show H ≤ 2*(H-1) by omega)
  have d := sub_nonneg.mpr (volume_mono (show H-2 ≤ H-1 by omega) r)
  have e := mul_le_mul_of_nonneg_left (volume_mono (show H-1 ≤ H by omega) r)
    (Nat.cast_nonneg (α:=ℝ) r)
  apply le_of_mul_le_mul_right _ (show 0 < (H:ℝ) by positivity)
  linarith only [x,y,e,mul_le_mul_of_nonneg_left p d,
    mul_le_mul_of_nonneg_right small (volume_nonneg H r)]

lemma top_loss (hp : 2 ≤ H) (len : H-2 ≤ L)
    (small : (r:ℝ) ≤ δ*H) : volume H r - volume L r ≤ 3*δ*volume H r :=
  (sub_le_sub_left (volume_mono len r) _).trans (lose_two hp small)

lemma split_volume (H r j : ℕ) :
    volume H (r+j) = volume H r * volume (H-r) j := by
  have h := Nat.descFactorial_mul_descFactorial (n:=H) (k:=r) (m:=r+j) (by omega)
  rw [Nat.add_sub_cancel_left,mul_comm] at h
  simp only [volume,← Nat.cast_mul,h]

lemma extensions (hp : 0 < H) (cap : (j:ℝ)*(r+j:ℝ) ≤ δ*H) :
    volume H (r+j) ≤ volume H r * (H:ℝ)^j ∧
    volume H r * (H:ℝ)^j - volume H (r+j) ≤ δ*(volume H r * (H:ℝ)^j) := by
  rw [split_volume]
  constructor
  · exact mul_le_mul_of_nonneg_left
      ((volume_mono (Nat.sub_le _ _) _).trans (volume_le ..)) (volume_nonneg ..)
  have cost : (j:ℝ)*((H:ℝ)-((H-r+1-j:ℕ):ℝ)) ≤ δ*H := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg (α:=ℝ) j)) cap
    rw [sub_le_iff_le_add]
    exact_mod_cast (show H ≤ r+j+(H-r+1-j) by omega)
  have low : ((H-r+1-j:ℕ):ℝ)^j ≤ volume (H-r) j := by
    unfold volume
    exact_mod_cast Nat.pow_sub_le_descFactorial (H-r) j
  rw [← mul_sub,mul_left_comm δ]
  exact mul_le_mul_of_nonneg_left
    ((sub_le_sub_left low _).trans (cutoff_cost hp cost)) (volume_nonneg ..)

#print axioms extensions
end
end PowerCounts
