import PrefixStatement

/-! Unified statement for all fixed numbers of omissions, including one.
Ordinary means use the first N odd inputs. Limits on a binary interval
use the complete set of odd inputs with H = h+1. -/
namespace SingleStatement
open Finset Real Filter PrefixStatement DyadicLaw Representation
open scoped Topology
noncomputable section

def bounds (r : ℕ) (f : ℝ → ℝ) (L a b : ℝ) :=
  ∀ B T m, 0 < B → cycle B T →
    |a - lowerModel B T r f| ≤ 5*L/B ∧
    |b - upperModel B T r m f| ≤ 5*L/B + 1/(2:ℝ)^m

def statistics : Prop :=
  ∀ r : ℕ, ∀ f L, good f L → ∃ a b, laws r f a b ∧ bounds r f L a b ∧
    a/2 ≤ b ∧ (ConvexOn ℝ (Set.Icc 0 1) f → b ≤ a) ∧
    Tendsto (firstN (takePowers r f)) atTop (𝓝 a) ∧ twoStops (leave r f) 1 a b

def moments : Prop :=
  ∀ r : ℕ, Tendsto (firstN (takePowers r id)) atTop (𝓝 (8/π^2)) ∧
    Tendsto (firstN (leave r id)) atTop (𝓝 (8/π^2)) ∧
    laws r id (8/π^2) (8/π^2) ∧
    (∃ a b : ℝ, laws r (fun x => x^2) a b ∧
      twoStops (leave r (fun x => x^2)) 1 a b ∧
      (if r=0 then 3 else 1) * (8/π^2)^2 / (512*4^r) ≤ (2*b+a)/3 - b) ∧
    ¬hasMean (leave r (fun x => x^2))

def conclusion := DyadicLaw.conclusion ∧ PrefixStatement.conclusion ∧ statistics ∧ moments

end
end SingleStatement
