import ProfileState

/-! A finite list of nonnegative lengths of total at most one. These
can be either log primes or a truncation of a random partition. -/
noncomputable section
open Finset DeltaLimit
namespace DivisorProfile

structure Pieces where
  indices : Finset ℕ
  size : ℕ → ℝ
  unit : ∀ i ∈ indices, size i ∈ Set.Icc (0:ℝ) 1
  cap : ∑ i ∈ indices, size i ≤ 1

namespace Pieces

def value (p : Pieces) (j : ℕ) := ∑ i ∈ p.indices, p.size i ^ (j+1)

def state (p : Pieces) : Space :=
  fun j => Set.projIcc _ _ zero_le_one (p.value j)

def spectrum (p : Pieces) (u : ℝ) : ℂ := ∏ i ∈ p.indices, bit u (p.size i)

lemma state_val (p : Pieces) (j : ℕ) : (p.state j : ℝ) = p.value j := by
  suffices h : p.value j ∈ Set.Icc (0:ℝ) 1 by rw [state,Set.projIcc_of_mem _ h]
  unfold value
  refine ⟨sum_nonneg fun i hi => pow_nonneg (p.unit i hi).1 _, ?_⟩
  refine le_trans (sum_le_sum fun i hi => ?_) p.cap
  obtain ⟨lo,hi⟩ := p.unit i hi
  rw [pow_succ']
  exact mul_le_of_le_one_right lo (pow_le_one₀ lo hi)

def ofPrimes {x n : ℕ} (h : Valid x n) : Pieces :=
  ⟨n.primeFactors,ratio x,fun _ hi => ratio_mem h hi,first h⟩

lemma prime_state {x n : ℕ} (h : Valid x n) : (ofPrimes h).state = point x n := rfl

#print axioms state_val
end Pieces
end DivisorProfile
