import LawEuler

/-! The same local density governs sums of two positive squarefree
integers and pairs at a positive difference. Both parities enter and
the prime 2 is included. Counts of sums are ordered. -/
namespace PairSeries
open PairBound PairBound.Correlation PairBound.Law Finset Filter
open scoped Classical
noncomputable section

def compare : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop,
    ∀ (P H : Finset ℕ) (b N : ℕ) (F : Test), Primes P → H.card ≤ 2 →
      (∀ a ∈ H, a ≤ X) → 0 < b → b+N ≤ X+1 →
      (∀ a ∈ H, a < b ∨ b+N ≤ a) → Bounded F 1 →
      |total 2 (mask 1 H) P b (range N) F - N*ideal 2 (mask 1 H) P F| ≤
        C*(X:ℝ)^(5/8+δ)

def series (m : ℕ) : ℝ :=
  ∏' p : Nat.Primes, (1 - (if p.val^2 ∣ m then 1 else 2) / (p.val:ℝ)^2)

def sums (m : ℕ) : ℕ :=
  ((Icc 1 (m-1)).filter (fun n => Squarefree n ∧ Squarefree (m-n))).card

def differences (X m : ℕ) : ℕ :=
  ((Icc 1 (X-m)).filter (fun n => Squarefree n ∧ Squarefree (n+m))).card

def result : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop, ∀ m : ℕ, 0 < m → m ≤ X →
    |(sums m:ℝ) - ((m-1:ℕ):ℝ)*series m| ≤ C*(X:ℝ)^(5/8+ε) ∧
    |(differences X m:ℝ) - ((X-m:ℕ):ℝ)*series m| ≤ C*(X:ℝ)^(5/8+ε)

end
end PairSeries
