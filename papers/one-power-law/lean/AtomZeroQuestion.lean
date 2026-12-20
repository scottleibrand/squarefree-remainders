import AtomPrimeQuestion

/-! Left endpoint of the empirical success distribution. All
densities here are per integer, and count only odd inputs. -/

namespace LocalLaw
open Finset Filter Representation
open scoped Classical Topology
noncomputable section

def smallRate (z : ℝ) (X : ℕ) :=
  (((Ioc 0 X).filter (fun n => Odd n ∧ actual 1 n ≤ z)).card:ℝ)/X

def failRate (a X : ℕ) :=
  (((Ioc 0 X).filter (fun n => Odd n ∧ ∀ e ≥ a, 2^e < n →
    ¬ Squarefree (n-2^e))).card:ℝ)/X

def finiteCover : Prop :=
  ∃ s : Finset ℕ, (∀ p ∈ s, p.Prime ∧ 2 < p) ∧
    ∃ f : ℕ → ℕ, ∀ e : ℕ, ∃ p ∈ s, e ≡ f p [MOD orderOf (2 : ZMod (p^2))]

def leftClaim : Prop :=
  ∃ d : ℝ, 0 ≤ d ∧ d ≤ 2/(10:ℝ)^514 ∧ (0 < d ↔ finiteCover) ∧
    Tendsto (failRate 0) atTop (𝓝 d) ∧ Tendsto (failRate 1) atTop (𝓝 d) ∧
    (∀ u : ℕ → ℝ, (∀ X, 0 ≤ u X) → Tendsto u atTop (𝓝 0) →
      Tendsto (fun X => smallRate (u X) X) atTop (𝓝 d)) ∧
    (∀ z : ℝ, mass z ↔ z = 0 ∧ 0 < d)

end
end LocalLaw
