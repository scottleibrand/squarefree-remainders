import MultipleQuestion

/-! The quantitative statement for all integers with the unavoidable
loss of one exponent on multiples of four. No new distribution assumptions. -/
namespace AllMultipleQuestion
open MultipleQuestion
noncomputable section

def dimension (k n : ℕ) := if 4 ∣ n then k-1 else k

def claim : Prop :=
  (∀ k n : ℕ, 4 ∣ n → ∀ w, valid k n w → 1 ∈ w) ∧
  ∃ k₀ : ℕ, 1 < k₀ ∧ ∀ k ≥ k₀, ∃ c : ℝ, 0 < c ∧
    rate (fun n => ¬rich k (dimension k n) c n)

end
end AllMultipleQuestion
