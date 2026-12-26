import PairInput

/-! Two additional conditional targets for the same finite comparison.
No estimate for the input itself is asserted in this file. -/
namespace PairInput

theorem at_5_8 (h : Positive (5/8)) : Labelled (5/8) :=
  labelled (t:=3) (y:=5) (by decide) (by decide) (by norm_num) h

theorem at_16_25 (h : Positive (16/25)) : Labelled (16/25) :=
  labelled (t:=9) (y:=16) (by decide) (by decide) (by norm_num) h

#print axioms at_5_8
#print axioms at_16_25
end PairInput
