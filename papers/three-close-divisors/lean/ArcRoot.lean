import ArcEntropy
/-! A small equation residual at the anchor implies a quantitative
distance bound for any solution in the defining interval. -/
noncomputable section
open Real Set
namespace AiryODE.Arc
open TripleEntropy

def lambda : ℝ := log (3/2) / log 3

theorem lambda_band : Band lambda 369070246428542562900472885
    369070246428542562900472887 :=
  logRatio.div log3 _ _ (by decide +kernel)

theorem lambda_low : 1/3 ≤ lambda :=
  le_trans (by norm_num [num,scale]) lambda_band.1

theorem rate_band : Band (rate anchor) 986408600917885593998814491
    986408600917885593998814493 :=
  Band.one.div logShape _ _ (by decide +kernel)

theorem anchor_pos : 0 < rate anchor := rate_band.pos (by decide)
theorem anchor_cap : rate anchor ≤ 1 := rate_band.2.trans (by norm_num [num,scale])

theorem eq_lambda (v : ℝ) : equation v = area v + lambda * log v := by
  unfold equation lambda;ring

theorem anchor_residual : |equation (rate anchor)| ≤ 3*eps := by
  have a : 1 ≤ shape anchor := le_trans (by norm_num [num,scale]) logShape.1
  have v := rate_band.mul logLift 128342931282569307812735064 128342931282569307812735066
    (by decide +kernel)
  have u := v.sub area_anchor 5050581523896653315657482 5050581523896653315658041
    (by decide +kernel)
  have w := lambda_band.mul logLog 5050581523896653315657761 5050581523896653315657762
    (by decide +kernel)
  have z : log (rate anchor) = -log (shape anchor) := by rw [rate,one_div,log_inv]
  rw [eq_lambda,area_eq span_anchor a,z,mul_neg,abs_le]
  norm_num [Band,num,scale,eps] at u w ⊢
  constructor <;> linarith only [u.1,u.2,w.1,w.2]

variable {x y v : ℝ}
theorem log_step (p : 0 < x) (h : x ≤ y) (u : y ≤ 1) :
    y-x ≤ log y - log x := by
  have q := p.trans_le h
  have s := log_le_sub_one_of_pos (div_pos p q)
  rw [log_div p.ne' q.ne'] at s
  have e : x/y ≤ x-y+1 := (div_le_iff₀ q).mpr
    (by nlinarith only [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr u)])
  linarith

theorem equation_step (p : 0 < x) (h : x ≤ y) (u : y ≤ 1) :
    y-x ≤ 3*(equation y - equation x) := by
  have k := mul_le_mul lambda_low (log_step p h u) (sub_nonneg.mpr h)
    (le_trans (by norm_num) lambda_low)
  rw [eq_lambda,eq_lambda]
  linarith only [k,am h]

theorem rate_error (p : 0 < v) (h : v ≤ 1) (e : equation v = 0) :
    |v - rate anchor| ≤ 9*eps := by
  have b := abs_le.mp anchor_residual
  rcases le_total (rate anchor) v with a|a
  · rw [abs_of_nonneg (sub_nonneg.mpr a)]
    linarith only [equation_step anchor_pos a h,b.1,e]
  · rw [abs_of_nonpos (sub_nonpos.mpr a)]
    linarith only [equation_step p a anchor_cap,b.2,e]

theorem root_band (p : 0 < v) (h : v ≤ 1) (e : equation v = 0) :
    Band v 986408600917885593998813591 986408600917885593998815393 :=
  rate_band.shift (rate_error p h e) _ _ (by norm_num [num,scale,eps])

#print axioms lambda_band
#print axioms anchor_residual
#print axioms equation_step
#print axioms rate_error
#print axioms root_band
end AiryODE.Arc
