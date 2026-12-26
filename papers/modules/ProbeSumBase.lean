import FibreQuestion

/-! Count positive integers through X and on a single dyadic interval.
A right endpoint belongs to the earlier of two adjacent intervals. -/
namespace Probe
open Finset
open scoped Classical
noncomputable section

def total (P : ℕ → Prop) (X : ℕ) : ℝ := ((Icc 1 X).filter P).card
def band (P : ℕ → Prop) (L : ℕ) : ℝ :=
  ((Ioc (2^L) (2^(L+1))).filter P).card

end
end Probe
