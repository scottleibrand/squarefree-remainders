import PairPhase
import PairFive

/-! The complete positive pair bound and the uniform labelled
comparison. No counting hypothesis or Weil bound remains. -/
namespace PairInput

theorem positive : Positive (5/8) := positive_of_weil PairLocal.two_poles

theorem five_eighths : Labelled (5/8) := at_5_8 positive

#print axioms positive
#print axioms five_eighths
end PairInput
