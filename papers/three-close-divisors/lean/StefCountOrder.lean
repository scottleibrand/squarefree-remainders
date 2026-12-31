import StefSupply
import StefChord
namespace StefCount
open Real Filter Topology

noncomputable def beta : ℝ := 1 - 1/log 3 - log (log 3)/log 3
noncomputable def shape (N : ℕ) : ℝ :=
  ((N:ℝ) / (log N)^beta) / (log (log N))^((3:ℝ)/2)
noncomputable def scale (N : ℕ) : ℝ :=
  (log N)^(1-beta) / (log (log N))^((3:ℝ)/2)
noncomputable def reciprocal (S : Finset ℕ) : ℝ := ∑ m ∈ S, (1:ℝ)/m

theorem identity {N : ℕ} (h : 1 < N) :
    shape N * log N = N * scale N := by
  have hl : 0 < log N := log_pos (by exact_mod_cast h)
  unfold shape scale
  rw [Real.rpow_sub hl,Real.rpow_one]
  ring

/-- Counts of sparse products having a supply of admissible prime
extensions, and a harmonic upper bound for all sparse products, suffice. -/
theorem order {A : ℝ} (ha : 1 < A) (l u : ℝ)
    (low : ∀ᶠ N : ℕ in atTop, ∃ S : Finset ℕ,
      (∀ m ∈ S, 0 < m ∧ Sparse A m) ∧
      (∀ m ∈ S, 128 ≤ (N:ℝ)/m) ∧
      (∀ m ∈ S, A*m*log N ≤ (N:ℝ)/m/4) ∧
      l*scale N ≤ reciprocal S)
    (high : ∀ᶠ N : ℕ in atTop, reciprocal (exceptions A N) ≤ u*scale N) :
    ∀ᶠ N : ℕ in atTop,
      l/4 * shape N ≤ (exceptions A N).card ∧
      ((exceptions A N).card:ℝ) ≤ (log 4+5)*u * shape N := by
  filter_upwards [low,high,eventually_gt_atTop 1] with N hl hu hN
  obtain ⟨S,hs,hb,hm,hlo⟩ := hl
  have hlog : 0 < log N := log_pos (by exact_mod_cast hN)
  constructor
  · apply le_of_mul_le_mul_right _ hlog
    rw [mul_assoc, identity hN]
    have hr := (mul_le_mul_of_nonneg_left hlo (show 0 ≤ (N:ℝ)/4 by positivity)).trans
      (produce ha S hs hb hm)
    linarith only [hr]
  · apply le_of_mul_le_mul_right _ hlog
    rw [mul_assoc, identity hN]
    have h4 : 0 ≤ log 4 := log_nonneg (by norm_num)
    have hr := (transfer N A).trans (mul_le_mul_of_nonneg_left hu (by positivity))
    linarith only [hr]
end StefCount
#print axioms StefCount.identity
#print axioms StefCount.order
