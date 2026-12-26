import PrefixStatement

/-! Every number of chosen powers in one interval, on the same input.
The failure density always counts the first N odd inputs starting at one.
The upper margin D counts available powers left unused. -/
namespace CutoffStatement
open Filter PowerStatement PrefixStatement ZeroStatement
open scoped Topology
noncomputable section

def misses (L D n : ℕ) : Prop :=
  ∃ k : ℕ, L ≤ k ∧ k+D ≤ H n ∧ U k n = 0

def negligible (P : ℕ → Prop) : Prop :=
  Tendsto (firstN (fun n => yes (P n))) atTop (𝓝 0)

def endpoints (a b : ℕ → ℝ) : Prop :=
  ∀ r : ℕ,
    Tendsto (firstN (noChoice r)) atTop (𝓝 (a r)) ∧
    Tendsto (late r) atTop (𝓝 (b r)) ∧
    0 ≤ a (r+1) ∧
    a (r+1) + (a r - a (r+1))/2^(r+1) ≤ b r ∧ b r ≤ a r ∧
    (0 < a r ↔ obstructs r) ∧
    (0 < a r → a (r+1) < b r ∧ b r < a r)

def conclusion : Prop :=
  (∃ a b : ℕ → ℝ, endpoints a b) ∧
  (∃ R : ℕ, 0 < R ∧ (∀ r : ℕ, obstructs r ↔ r < R) ∧
    (R = 1 ↔ ¬orderCover) ∧
    (∀ L D : ℕ, negligible (misses L D) ↔ R ≤ L ∧ R < D)) ∧
  (negligible (misses 1 2) ↔ ¬orderCover)

end
end CutoffStatement
