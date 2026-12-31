import ArcCoefficient
import TripleTiltPrice
import TripleWindowMass

/- Explicit rational intervals for the same three constants as in the count. -/
namespace AiryODE.Arc
open Real TripleCount TripleEntropy
noncomputable section

private theorem log_upper {x y : ℝ} (px : 0 < x) (py : 1/2 ≤ y)
    (d : |x-y| ≤ 9*eps) : log x - log y ≤ 18*eps := by
  have q : 0 < y := by linarith
  have z := log_le_sub_one_of_pos (div_pos px q)
  rw [log_div px.ne' q.ne'] at z
  have m := mul_le_mul_of_nonneg_left py (show 0 ≤ 18*eps by linarith [eps_pos])
  have w : x/y ≤ 18*eps+1 := (div_le_iff₀ q).mpr (by linarith [(abs_le.mp d).2])
  linarith

theorem three_digits {v : ℝ} (p : 0 < v) (h : v ≤ 1) (e : equation v = 0) :
    (1135132382713655 / 10^18 < leadingCost v ∧ leadingCost v < 1135132382713656 / 10^18) ∧
    (76002110736457206 / 10^18 < airyCost v ∧ airyCost v < 76002110736457207 / 10^18) ∧
    (795248646187809233 / 10^18 < polynomial v ∧ polynomial v < 795248646187809234 / 10^18) := by
  have a := root_band p h e
  have b := offset p h e
  have c := airy_digits p h e
  have r := rate_error p h e
  have q : 1/2 ≤ rate anchor := (show (1:ℝ)/2 ≤ num 986408600917885593998814491 by
    norm_num [num,scale]).trans rate_band.1
  have q' : 1/2 ≤ v := (show (1:ℝ)/2 ≤ num 986408600917885593998813591 by
    norm_num [num,scale]).trans a.1
  have j := log_upper p q r
  rw [abs_sub_comm] at r
  have k := log_upper anchor_pos q' r
  have z : log (rate anchor) = -log (shape anchor) := by rw [rate,one_div,log_inv]
  rw [z] at j k
  have t := logLog
  norm_num [Band,num,scale,eps] at j k t a b
  have d : Band (-log v) 13684607666889019478966656 13684607666889019478970258 := by
    norm_num [Band,num,scale]
    constructor <;> linarith only [j,k,t.1,t.2]
  have f := d.mul inv_g 12456266699400750720979692 12456266699400750720982973 (by decide +kernel)
  rw [← mul_div_assoc,mul_one,neg_div] at f
  norm_num [Band,num,scale] at f
  refine ⟨?_,?_,?_⟩
  · unfold leadingCost
    constructor <;> linarith only [a.1,a.2,f.1,f.2]
  · constructor <;> linarith only [c.1,c.2]
  · unfold polynomial refund
    rw [one_div]
    constructor <;> linarith only [b.1,b.2]

end
end AiryODE.Arc
#print axioms AiryODE.Arc.three_digits
