import ArcLog
/-! Anchor the comparison at one rational abscissa near the join.
Intervals use 27 fractional digits throughout. -/
noncomputable section
open Real
namespace AiryODE.Arc

def scale : ℕ := 10^27
def num (k : ℕ) : ℝ := (k:ℝ)/(scale:ℝ)
def width : ℝ := num 69477585933429918114734992
def anchor : ℝ := 3/2 + width
def shape (s : ℝ) := log (s/(s-1))
def lift (s : ℝ) := log (2*(s-1))
def eps : ℝ := 1/10^25

def Band (x : ℝ) (l u : ℕ) := num l ≤ x ∧ x ≤ num u

theorem eps_pos : 0 < eps := by unfold eps;positivity
theorem eps_small : eps < 1/100 := by norm_num [eps]
theorem width_pos : 0 < width := by norm_num [width,num,scale]
theorem width_small : width < 7/100 := by norm_num [width,num,scale]
theorem anchor_low : 3/2 < anchor := by unfold anchor;linarith [width_pos]
theorem anchor_high : anchor < 157/100 := by unfold anchor;linarith [width_small]

theorem log3 : Band (log 3) 1098612288668109691395245236 1098612288668109691395245237 := by
  have v := (show Log.Check 1 2 50 1098612288668109691395245236
    1098612288668109691395245237 (10^27) by decide +kernel).enclose
  norm_num [Band,num,scale] at v ⊢
  exact v

theorem logRatio : Band (log (3/2)) 405465108108164381978013115 405465108108164381978013116 := by
  have v := (show Log.Check 1 5 26 405465108108164381978013115
    405465108108164381978013116 (10^27) by decide +kernel).enclose
  norm_num [Band,num,scale] at v ⊢
  exact v

theorem logLift : Band (lift anchor) 130111326242636160956564482
    130111326242636160956564483 := by
  have v := (show Log.Check 4342349120839369882170937 66842349120839369882170937 15
    130111326242636160956564482 130111326242636160956564483 (10^27) by decide +kernel).enclose
  norm_num [lift,anchor,width,Band,num,scale] at v ⊢
  exact v

theorem logShape : Band (shape anchor) 1013778670491586511768552793
    1013778670491586511768552794 := by
  have v := (show Log.Check 31250000000000000000000000 66842349120839369882170937 50
    1013778670491586511768552793 1013778670491586511768552794 (10^27) by decide +kernel).enclose
  norm_num [shape,anchor,width,Band,num,scale] at v ⊢
  exact v

theorem logLog : Band (log (shape anchor)) 13684607666889019478968456
    13684607666889019478968458 := by
  have v := (show Log.Check 13778670491586511768552793 2013778670491586511768552793 9
    13684607666889019478968456 13684607666889019478968457 (10^27) by decide +kernel).enclose.1
  have w := (show Log.Check 6889335245793255884276397 1006889335245793255884276397 9
    13684607666889019478968457 13684607666889019478968458 (10^27) by decide +kernel).enclose.2
  have p : 0 < num 1013778670491586511768552793 := by norm_num [num,scale]
  refine ⟨le_trans ?_ (log_le_log p logShape.1),
    (log_le_log (p.trans_le logShape.1) logShape.2).trans ?_⟩
  · norm_num [num,scale] at v ⊢
    exact v
  · norm_num [num,scale] at w ⊢
    exact w

#print axioms log3
#print axioms logRatio
#print axioms logLift
#print axioms logShape
#print axioms logLog
end AiryODE.Arc
