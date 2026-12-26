import PairFullCompare
import PairSeries

/-! Uniform two-sided absolute error for ordered squarefree sums
and positive squarefree differences, including the prime 2. -/
namespace PairSeries

theorem uniform : result := from_compare PairFull.two

#print axioms uniform
end PairSeries
