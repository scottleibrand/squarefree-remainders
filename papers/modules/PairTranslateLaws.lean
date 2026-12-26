import PairTranslateCount
import PairCurve
import PairPolePrime
import PairPoleMod
import PairPoleSimple

/-! Combine the rational descent, characteristic-zero identity,
integer height bound, and root lifts. The translation estimate is
unconditional and does not appeal to a prime distribution theorem. -/
namespace PairEnergy
open Finset
open scoped Classical
noncomputable section
open PairLifts (primes)
variable {Q V Z H X U q v a : ℕ} {n : Quad} {t : ℤ} {L : Finset ℕ} {S : Finset (ℕ × ℕ)}

theorem laws : polynomialLaws :=
  ⟨degree_P,poly_of_admissible,P_nonzero,simple PairSingular.cusp_free⟩

theorem translated : averaged := average_of laws

#print axioms laws
#print axioms translated
end
end PairEnergy
