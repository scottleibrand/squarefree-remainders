import RepresentationLimitQuestion

/-! A fixed number of powers retains a residue bias. The low side
holds even for a single power and needs no exceptional set. -/
namespace Representation
open Real
noncomputable section

def relative (k n : ℕ) : ℝ :=
  1 - ((-1:ℝ)/2)^k * (if n%3 = 0 then 2 else -1) / 8

/-- An odd subprogression with a uniform upper bound. -/
def lowOn (k d a : ℕ) (c : ℝ) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ b m : ℕ, Odd b ∧ 0 < m ∧ d ∣ m ∧ b ≡ a [MOD d] ∧
    ∀ j : ℕ, actual k (b + 2*m*j) ≤ c + η

/-- An odd subprogression with a lower bound apart from a small exceptional set. -/
def highOn (k d a : ℕ) (c : ℝ) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ b m : ℕ, Odd b ∧ 0 < m ∧ d ∣ m ∧ b ≡ a [MOD d] ∧
    negligible (fun n => n ≡ b [MOD 2*m] ∧ actual k n < c - η)

def biasClaim : Prop :=
  (∀ k : ℕ, 0 < k → ∀ a : ℕ, Odd a →
    lowOn k 9 a (relative k a * (8/π^2))) ∧
  ∃ K : ℕ, 0 < K ∧ ∀ k ≥ K, ∀ a : ℕ, Odd a →
    highOn k 9 a (relative k a * (8/π^2))

end
end Representation
