import PowerRare
import PowerLaw

/-! At arbitrary parity the actual count is divided by the number of ways
to choose the free exponents. The denominator deliberately uses the full
height at n. The resulting cost is uniformly small in the sparse range. -/
namespace PowerCounts
open AllMultipleQuestion Representation Finset Spread
open scoped Classical
noncomputable section
variable {k n H d : ℕ} {δ : ℝ}

def density (k n : ℕ) : ℝ :=
  (count k n:ℝ) / (Nat.log 2 n).choose (dimension k n)

def distinctChance (H d : ℕ) := volume H d / (H:ℝ)^d

lemma wins_le (H d n : ℕ) : total H d (represents n) ≤ volume H d := by
  rw [total,flag_sum,← draw_size]
  exact size_mono (fun _ hw => draw_mem.mpr ⟨(mem_filter.mp hw).1,(mem_filter.mp hw).2.1⟩)

lemma converted (hk : 0 < k) (hn : 0 < n) :
    density k n =
    total (Nat.log 2 (core n)) (dimension k n) (represents (core n)) /
      volume (Nat.log 2 n) (dimension k n) := by
  rw [total,flag_sum,size,ordered_card,volume,Nat.descFactorial_eq_factorial_mul_choose,
    Nat.cast_mul,Nat.cast_mul,density,exact_count hk hn]
  exact (mul_div_mul_left _ _ (show ((dimension k n).factorial:ℝ) ≠ 0 by positivity)).symm

theorem bounded (hk : 0 < k) (hn : 0 < n) : 0 ≤ density k n ∧ density k n ≤ 1 := by
  rw [converted hk hn]
  refine ⟨div_nonneg (total_low ..) (volume_nonneg ..),?_⟩
  by_cases p : dimension k n ≤ Nat.log 2 n
  · exact (div_le_one (volume_pos p)).mpr
      ((wins_le ..).trans (volume_mono (lengths hn).2.1 _))
  simp [volume,Nat.descFactorial_of_lt (lt_of_not_ge p)]

theorem density_scale (hk : 0 < k) (hn : 0 < n)
    (hp : 2 ≤ Nat.log 2 n) (size : dimension k n ≤ Nat.log 2 (core n))
    (cap : (dimension k n:ℝ) ≤ δ*Nat.log 2 n) :
    |density k n - fraction (dimension k n) (core n)| ≤ 3*δ := by
  obtain ⟨_,le,hi⟩ := lengths hn
  rw [converted hk hn,fraction]
  exact denominator (volume_pos (size.trans le)) (volume_pos size)
    (volume_mono le _) (total_low ..) (wins_le ..) (top_loss hp (by omega) cap)

theorem exact_scale (k n : ℕ) :
    frequency k n = density k n * distinctChance (Nat.log 2 n) (dimension k n) := by
  unfold frequency density distinctChance volume
  simp only [Nat.descFactorial_eq_factorial_mul_choose,Nat.cast_mul]
  by_cases le : dimension k n ≤ Nat.log 2 n
  · have c : ((Nat.log 2 n).choose (dimension k n):ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos le).ne'
    rw [div_mul_div_comm,mul_left_comm (count k n:ℝ),← mul_assoc,mul_comm _ (count k n:ℝ),
      mul_comm _ ((Nat.log 2 n).choose (dimension k n):ℝ),mul_div_mul_left _ _ c]
  have z := Nat.choose_eq_zero_of_lt (lt_of_not_ge le)
  have low : count k n = 0 := by
    have dk : dimension k n ≤ k := by unfold dimension;split <;> omega
    have chk := wins_le (Nat.log 2 n) k n
    rw [volume,Nat.descFactorial_of_lt (show Nat.log 2 n < k by omega),total,flag_sum,
      size,ordered_card,Nat.cast_le] at chk
    exact (Nat.mul_eq_zero.mp (Nat.eq_zero_of_le_zero chk)).resolve_left (by positivity)
  simp [low,z]

#print axioms exact_scale
end
end PowerCounts
