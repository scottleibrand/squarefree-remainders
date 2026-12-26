import DyadicStatement
import Mathlib.Analysis.Convex.Jensen

/-! Two limiting laws for complete binary blocks. The argument tests a
success fraction with an arbitrary bounded Lipschitz function. Its finite
formulas have a height-independent error in the limit. -/
namespace DyadicLaw
open Finset Real Filter JointStatement DyadicStatement Representation TerminalStatement
open scoped Topology
noncomputable section

def good (f : ℝ → ℝ) (L : ℝ) :=
  0 < L ∧ (∀ x, 0 ≤ x → x ≤ 1 → 0 ≤ f x ∧ f x ≤ 1) ∧
  ∀ x y, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 → |f x - f y| ≤ L * |x - y|

def avg (m : ℕ) (f : ℕ → ℝ) := (∑ i ∈ range m, f i) / m

def early (r h : ℕ) (f : ℝ → ℝ) := block h (fun n => f (fraction r n))
def late (r h : ℕ) (f : ℝ → ℝ) := block h (fun n => f (fraction (h-r) n))

def term (B T r x i : ℕ) := model B T r (x + opposite B (2^(1+i)))
def atLength (B T r t : ℕ) (f : ℝ → ℝ) :=
  avg (product B) (fun x => f (avg t (term B T r x)))
def lowerModel (B T r : ℕ) (f : ℝ → ℝ) :=
  avg (product B) (fun x => f (model B T r x))
def upperModel (B T r m : ℕ) (f : ℝ → ℝ) :=
  ∑ j ∈ range m, atLength B T r (j+1) f / (2:ℝ)^(j+1)

def laws (r : ℕ) (f : ℝ → ℝ) (a b : ℝ) :=
  Tendsto (fun h => early r h f) atTop (𝓝 a) ∧
  Tendsto (fun h => late r h f) atTop (𝓝 b)

def compare : Prop :=
  ∀ r, 0 < r → ∀ f L, good f L → ∃ a b, laws r f a b ∧
    (∀ B T m, 0 < B → cycle B T →
      |a - lowerModel B T r f| ≤ 5*L/B ∧
      |b - upperModel B T r m f| ≤ 5*L/B + 1/(2:ℝ)^m) ∧
    a/2 ≤ b ∧ (ConvexOn ℝ (Set.Icc 0 1) f → b ≤ a)

def firstTwo : Prop :=
  ∀ r, 0 < r → laws r id (8/π^2) (8/π^2) ∧
    ∃ a b, laws r (fun x => x^2) a b ∧
      3 * (8/π^2)^2 / (512*4^r) ≤ a - b

def conclusion := averageTail ∧ compare ∧ firstTwo
end
end DyadicLaw
