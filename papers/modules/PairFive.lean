import PairFourier
import PairSieve
import PairTranslateSmall
import PairDyad
import PairInputTargets

/-! This conditional form isolates exactly the finite-field estimate.
The independent trace proof can discharge it without changing
the square-sieve argument. -/
namespace PairInput

theorem positive_of_weil (law : PairLocal.weil) : Positive (5/8) :=
  PairDyad.transfer_half (by norm_num)
    (PairEnergy.combine le_rfl (PairSieve.large (PairFourier.from_phase law)))

theorem labelled_of_weil (law : PairLocal.weil) : Labelled (5/8) :=
  at_5_8 (positive_of_weil law)

#print axioms positive_of_weil
#print axioms labelled_of_weil
end PairInput
