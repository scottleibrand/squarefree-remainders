import FirstOneStatement

/-! The one-omission failure limits from the waiting probabilities for a
single power. Time t uses the t positive exponents 1 through t. -/
namespace FirstWeightsStatement
open Finset Filter Real PrefixStatement FirstCurveStatement
open ZeroStatement (yes lateModel loss)
open scoped Classical Topology
noncomputable section

def blocked (B t x : ℕ) :=
  ∀ j : ℕ, 0 < j → j ≤ t → ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ B ∧ 2^j ≡ x [MOD p^2]

def prediction (B t : ℕ) :=
  DyadicLaw.avg (PrimeLawStatement.period B) (fun x => yes (blocked B t x))

def waiting (t n : ℕ) :=
  yes (∀ j : ℕ, 0 < j → j ≤ t → 2^j < n → ¬ Squarefree (n-2^j))

def partialMean (D : ℕ → ℝ) (m : ℕ) := ∑ j ∈ range m, D (j+1) / (2:ℝ)^(j+1)

def weights (D : ℕ → ℝ) :=
  ∀ t, Tendsto (fun B => prediction B t) atTop (𝓝 (D t)) ∧
    Tendsto (firstN (waiting t)) atTop (𝓝 (D t)) ∧
    0 ≤ D t ∧ D t ≤ 1 ∧
    ∀ B, 2 ≤ B → prediction B t ≤ D t ∧ D t ≤ prediction B t + loss B

def conclusion : Prop :=
  (∀ B T, Representation.cycle B T →
    lateModel B T 0 = partialMean (prediction B) T + prediction B T / (2:ℝ)^T) ∧
  ∃ D : ℕ → ℝ, ∃ a b : ℝ, weights D ∧ Antitone D ∧
    Tendsto D atTop (𝓝 a) ∧ Tendsto (firstN (noChoice 1)) atTop (𝓝 a) ∧
    (0 < a ↔ orderCover) ∧
    HasSum (fun j : ℕ => D (j+1)/(2:ℝ)^(j+1)) b ∧
    (∀ m, a / (2:ℝ)^m ≤ b - partialMean D m ∧
      b - partialMean D m ≤ D (m+1) / (2:ℝ)^m ∧
      D (m+1) / (2:ℝ)^m ≤ 1 / (2:ℝ)^m) ∧
    (let g := firstN (noOmission 0)
     let c := (2*b + (1-8/π^2))/3
     liminf g atTop = b ∧ limsup g atTop = c ∧
     ∀ x, cluster g x ↔ b ≤ x ∧ x ≤ c)

end
end FirstWeightsStatement
