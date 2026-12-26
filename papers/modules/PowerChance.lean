import PowerGrowing

/-! For the normalization using independent draws there is an exact factor
for distinctness. This can be small even when almost all sets are admissible. -/
namespace PowerCounts
open AllMultipleQuestion Representation
noncomputable section
variable {H d k n : ℕ} {ρ η : ℝ}

lemma chance_unit (H d : ℕ) : 0 ≤ distinctChance H d ∧ distinctChance H d ≤ 1 := by
  unfold distinctChance
  refine ⟨div_nonneg (volume_nonneg ..) (by positivity),?_⟩
  by_cases hp : (H:ℝ)^d = 0
  · simp [hp]
  exact (div_le_one (lt_of_le_of_ne (by positivity) (Ne.symm hp))).mpr (volume_le ..)

private lemma chances (H d : ℕ) :
    volume H d * (2*H + (d:ℝ)*((d:ℝ)-1)) ≤ 2*H*(H:ℝ)^d := by
  induction d with
  | zero => simp [volume]
  | succ d ih =>
    by_cases le : d ≤ H
    · have id : volume H (d+1) = ((H:ℝ)-d)*volume H d := by
        rw [volume,Nat.descFactorial_succ,Nat.cast_mul,Nat.cast_sub le,volume]
      rw [id,Nat.cast_succ,pow_succ]
      have e : 0 ≤ volume H d * (d:ℝ)^2 * (d+1:ℝ) :=
        mul_nonneg (mul_nonneg (volume_nonneg ..) (sq_nonneg _)) (by positivity)
      linarith only [e,mul_le_mul_of_nonneg_right ih (Nat.cast_nonneg (α:=ℝ) H)]
    rw [volume,Nat.descFactorial_of_lt (show H < d+1 by omega),Nat.cast_zero,zero_mul]
    positivity

lemma collision (hp : 0 < H) (d : ℕ) :
    distinctChance H d * ((d:ℝ)*((d:ℝ)-1)) ≤ 2*H := by
  have h : distinctChance H d * (2*H + (d:ℝ)*((d:ℝ)-1)) ≤ 2*H := by
    rw [distinctChance,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    exact chances H d
  linarith only [h,mul_nonneg (chance_unit H d).1 (show (0:ℝ) ≤ 2*H by positivity)]

lemma large_count (hp : 0 < H) (hd : k-1 ≤ d) (big : 4 ≤ k) (out : ρ*H < k)
    (ep : 0 < η) (cap : 8 ≤ η*ρ*k) : distinctChance H d ≤ η := by
  have a : (k:ℝ)/2 ≤ d := by
    rw [div_le_iff₀ (by norm_num : (0:ℝ) < 2)]
    exact_mod_cast (show k ≤ d*2 by omega)
  have b : (k:ℝ)/2 ≤ (d:ℝ)-1 := by
    have h : (k:ℝ)+2 ≤ d*2 := by exact_mod_cast (show k+2 ≤ d*2 by omega)
    linarith
  have t := mul_le_mul a b (by positivity) (by positivity)
  have c := mul_le_mul_of_nonneg_left t (chance_unit H d).1
  have e := mul_le_mul_of_nonneg_right cap (Nat.cast_nonneg (α:=ℝ) H)
  have f := mul_le_mul_of_nonneg_left out.le (show 0 ≤ η*k by positivity)
  apply le_of_mul_le_mul_right _ (show 0 < (k:ℝ)^2 by positivity)
  linarith only [c,e,f,collision hp d]

lemma chance_near (hp : 0 < H) (cap : (d:ℝ)^2 ≤ η*H) :
    1-distinctChance H d ≤ η := by
  have err := (extensions (r:=0) (j:=d) (δ:=η) hp (by simpa [sq] using cap)).2
  simp only [zero_add,volume,Nat.descFactorial_zero,Nat.cast_one,one_mul] at err
  have e : 1-η ≤ distinctChance H d := by
    rw [distinctChance,le_div_iff₀ (by positivity),volume]
    linarith only [err]
  linarith only [e]

#print axioms collision
end
end PowerCounts
