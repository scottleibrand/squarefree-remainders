import ProbeSumBase

/-! Translate or reflect a run of W powers of two. Count a low result
only on the inputs for which the entire line leaves positive remainders. -/
namespace Slope
open Finset
open scoped Classical
noncomputable section

def fine (S : Finset ℕ) (n : ℕ) := S.filter fun s => Squarefree (n-s)
def badLow (a : ℝ) (W : ℕ) (S : Finset ℕ) (n : ℕ) :=
  Odd n ∧ (∀ s ∈ S, s < n) ∧ ((fine S n).card:ℝ) < a*W
def line (S : Finset ℕ) (W : ℕ) :=
  ∃ A q : ℕ, Even A ∧
    (S = (Ioc 0 W).image (fun i => A + 2^(q+i)) ∨
     ((∀ i ∈ Ioc 0 W, 2^(q+i) ≤ A) ∧ S = (Ioc 0 W).image (fun i => A - 2^(q+i))))

end
end Slope
