import Rigidity.SharpAffine

namespace Rigidity
open Real
private theorem precise_lamA :
    24079848655293050709201 ≤ 10^23 * log (500/393) ∧
    10^23 * log (500/393) ≤ 24079848655293050709229 := by
  have h := precise_bounds (x := 107) (y := 893) (by decide) (by decide)
  dsimp only at h
  rw [show preciseLow 107 893 = 24079848655293050709201 by decide +kernel] at h
  norm_num at h ⊢
  exact h

private theorem precise_lamB :
    49922648792263878990391 ≤ 10^23 * log (1000/607) ∧
    10^23 * log (1000/607) ≤ 49922648792263878990419 := by
  have h := precise_bounds (x := 393) (y := 1607) (by decide) (by decide)
  dsimp only at h
  rw [show preciseLow 393 1607 = 49922648792263878990391 by decide +kernel] at h
  norm_num at h ⊢
  exact h

private theorem precise_halfA :
    29302967877837620130095 ≤ 10^23 * log (500/373) ∧
    10^23 * log (500/373) ≤ 29302967877837620130123 := by
  have h := precise_bounds (x := 127) (y := 873) (by decide) (by decide)
  dsimp only at h
  rw [show preciseLow 127 873 = 29302967877837620130095 by decide +kernel] at h
  norm_num at h ⊢
  exact h

private theorem precise_halfB :
    46680873834921635658767 ≤ 10^23 * log (1000/627) ∧
    10^23 * log (1000/627) ≤ 46680873834921635658795 := by
  have h := precise_bounds (x := 373) (y := 1627) (by decide) (by decide)
  dsimp only at h
  rw [show preciseLow 373 1627 = 46680873834921635658767 by decide +kernel] at h
  norm_num at h ⊢
  exact h

private theorem precise_rootE :
    60123198128199727165028 ≤ 10^23 * log (364873/200000) ∧
    10^23 * log (364873/200000) ≤ 60123198128199727165056 := by
  have h := precise_bounds (x := 164873) (y := 564873) (by decide) (by decide)
  dsimp only at h
  rw [show preciseLow 164873 564873 = 60123198128199727165028 by decide +kernel] at h
  norm_num at h ⊢
  exact h

theorem sharp_lam_line {r : ℝ} (hr : 0 < r) :
    90811/10^6*r - 113888/10^6 ≤ sharpSaving (log 2) r := by
  have ht := precise_two
  rw [div_one] at ht
  have hs : 90811/10^6 ≤ sharpSlope (393/1000) := by
    unfold sharpSlope
    norm_num
    linarith [precise_lamA.1,precise_lamB.1]
  have h := sharp_affine (p:=393/1000) (by norm_num) (by norm_num) hr (log 2)
  rw [exp_log (by norm_num),show (2:ℝ)+2=2*2 by norm_num,log_mul (by norm_num) (by norm_num)] at h
  linarith [mul_le_mul_of_nonneg_right hs hr.le]

theorem sharp_half_line {r : ℝ} (hr : 0 < r) :
    95136/10^6*r - 107880/10^6 ≤ sharpSaving (1/2) r := by
  have ht := precise_two
  rw [div_one] at ht
  have hs : 95136/10^6 ≤ sharpSlope (373/1000) := by
    unfold sharpSlope
    norm_num
    linarith [precise_halfA.1,precise_halfB.1]
  have he : exp (1/2) ≤ 164873/10^5 := by
    have ha : exp (1/2) * exp (1/2) = exp 1 := by rw [←exp_add]; norm_num
    nlinarith [precise_exp_one.2]
  have hl : log (2+exp (1/2)) ≤ log (364873/200000) + log 2 := by
    rw [← log_mul (by norm_num) (by norm_num)]
    exact log_le_log (by positivity) (by linarith)
  have h := sharp_affine (p:=373/1000) (by norm_num) (by norm_num) hr (1/2)
  linarith [precise_rootE.2,mul_le_mul_of_nonneg_right hs hr.le]

end Rigidity
