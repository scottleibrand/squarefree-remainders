import SlopeTest

/-! Only anchors coming from a small selection or a small omission matter.
There will be polynomially many tested lines in the binary height. -/
namespace Slope
open Finset BinaryLayer
open scoped Classical
noncomputable section

def plus (s : Finset ℕ) (W : ℕ) := (Ioc 0 W).image (fun i => value s + 2^i)
def minus (s : Finset ℕ) (q W : ℕ) := (Ioc 0 W).image (fun i => value s - 2^(q+i))

def prepared (R : ℕ → Prop) (a δ : ℝ) (h K n : ℕ) :=
  (∀ j, j ≤ K → ∀ s ∈ layer h j, ∀ W : ℕ, W ≤ h → δ*h ≤ (W:ℝ) →
    ¬shortfall R a W (plus s W) n) ∧
  (∀ j, j ≤ h → h-j ≤ K → ∀ s ∈ layer h j, ∀ q : ℕ, q ≤ h →
    ∀ W : ℕ, W ≤ h → δ*h ≤ (W:ℝ) → (∀ i ∈ Ioc 0 W, 2^(q+i) ≤ value s) →
    ¬shortfall R a W (minus s q W) n)

abbrev ready := prepared Squarefree

end
end Slope
