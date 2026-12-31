import Root
namespace TripleEntropy
open Real

/-- Coarse rational enclosures, independent of all floating point diagnostics. -/
theorem costRanges {v : ℝ} (hv : 0 < v) (eq : equation v = 0) :
    (7/10000 < 1 - v + log v / log 3 ∧ 1 - v + log v / log 3 < 18/10000) ∧
    (79/100 < 5/6 - (v - 1/log 3)/2 ∧ 5/6 - (v - 1/log 3)/2 < 80/100) := by
  obtain ⟨vl,vh⟩ := bracket hv eq
  have g : (1098:ℝ)/1000 < log 3 := by linarith [log_three_gt_d9]
  have j : log 3 < (11:ℝ)/10 := by linarith [log_three_lt_d9]
  have gp : 0 < log 3 := by linarith
  have r : 909/1000 < 1/log 3 := (lt_div_iff₀ gp).mpr (by linarith)
  have w : 1/log 3 < 911/1000 := (div_lt_iff₀ gp).mpr (by linarith)
  have a := log_le_sub_one_of_pos (inv_pos.mpr hv)
  rw [log_inv] at a
  have b : -(1-v)/v ≤ log v := by
    rw [show -(1-v)/v = 1 - v⁻¹ by field_simp; ring]
    linarith
  have z : 1 / (v * log 3) < 93/100 := by
    apply (div_lt_iff₀ (by positivity : 0 < v * log 3)).mpr
    have := mul_lt_mul_of_pos_right vl gp
    linarith
  have k := mul_lt_mul_of_pos_left z (by linarith : 0 < 1-v)
  have u := mul_lt_mul_of_pos_left r (by linarith : 0 < 1-v)
  have small : log v / log 3 ≤ -(1-v) * (1/log 3) := by
    rw [←mul_div_assoc,mul_one]
    exact div_le_div_of_nonneg_right (by linarith [log_le_sub_one_of_pos hv]) gp.le
  have large : -(1-v) * (1/(v*log 3)) ≤ log v / log 3 := by
    rw [←mul_div_assoc,mul_one,←div_div]
    exact div_le_div_of_nonneg_right b gp.le
  constructor <;> constructor <;> linarith
end TripleEntropy
#print axioms TripleEntropy.costRanges
