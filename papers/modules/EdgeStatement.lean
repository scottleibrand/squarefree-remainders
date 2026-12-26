import ScreenStatement
import TerminalStatement
import RepresentationLimitQuestion

/-! The closure of the range after deleting a small exceptional set.
A closed interval is tested with arbitrarily small positive slack. -/
namespace EdgeStatement
open Finset Real Representation PowerStatement JointStatement LayerStatement
open scoped Classical
noncomputable section

def key (B n : ℕ) (s : Finset ℕ) :=
  let v := ∑ i ∈ s, (2:ℕ)^i
  if v < n then TerminalStatement.opposite B (n-v) else v-n

/-- Number of viable choices whose largest omission is the one missing from s. -/
def weight (h k n : ℕ) (s : Finset ℕ) :=
  ((trials h k n).filter fun t => t ⊆ s ∧ s \ t ⊆ Ioc 0 (TerminalStatement.run h s)).card

def prediction (B T k n : ℕ) :=
  let h := H n
  if 2*k ≤ h then model B T k n else
    (∑ s ∈ powersetCard (h-1) (Ioc 0 h),
      model B T (h-k-1) (key B n s) * (weight h k n s : ℝ)) / (trials h k n).card

def localLaw : Prop :=
  ∀ B T, cycle B T → ∀ η : ℝ, 0 < η → ∃ N, ∀ n, Odd n → N ≤ H n →
    ∀ k, 0 < k → k+2 ≤ H n →
      |ScreenStatement.truncated B k n - prediction B T k n| ≤ η

def fullLaw : Prop :=
  ∃ K : ℕ, 2 < K ∧ ∀ η : ℝ, 0 < η → ∃ A, few (fun n =>
    ∃ B ≥ A, ∃ T, cycle B T ∧ ∃ k ≥ K, k+K ≤ H n ∧
    (D k n = 0 ∨ η < |fraction k n - prediction B T (d k n) (base n)|))

def covers (r : ℕ) (z e : ℝ) := ∀ x, Odd x → |limitModel r x-z| ≤ e

def fails (k n : ℕ) (z e : ℝ) := D k n = 0 ∨ e < |fraction k n-z|

def edge (f : ℕ → ℕ) (z e : ℝ) :=
  ∀ δ : ℝ, 0 < δ → few (fun n => Odd n ∧ fails (f (H n)) n z (e+δ))

def interval (a b : ℕ) (z e : ℝ) :=
  ∀ δ : ℝ, 0 < δ → few (fun n => Odd n ∧
    ∃ k ≥ a, k+b ≤ H n ∧ fails k n z (e+δ))

def allNumbers (a b : ℕ) (z e : ℝ) :=
  ∀ δ : ℝ, 0 < δ → few (fun n =>
    ∃ k ≥ a, k+b ≤ H n ∧ fails k n z (e+δ))

def equality : Prop :=
  ∃ R, 0 < R ∧ ∀ r ≥ R, ∀ z e : ℝ,
    (covers r z e ↔ edge (fun _ => r) z e) ∧
    (covers r z e ↔ edge (fun h => h-(r+1)) z e) ∧
    (covers r z e ↔ interval r (r+1) z e) ∧
    (covers r z e ↔ allNumbers (r+1) (r+2) z e) ∧
    (∀ j ≥ r, covers r z e → covers j z e)

def conclusion := localLaw ∧ fullLaw ∧ equality

end
end EdgeStatement
