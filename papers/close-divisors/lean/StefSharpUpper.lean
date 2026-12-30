import StefPNT
import StefDecay
namespace StefPrime
open StefCount Compare Real Filter

theorem upper_verified {A : ℝ} (ha : 1 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
      ((exceptions A N).card:ℝ) ≤ C * shape N := by
  obtain ⟨u,hu,h⟩ := reduction ha psiEstimate (fromSoft (StefGrid.bridge StefGrid.decay_verified))
  refine ⟨(log 4+5)*u,mul_pos (by linarith [log_pos (by norm_num : (1:ℝ)<4)]) hu,?_⟩
  filter_upwards [h,eventually_gt_atTop 1] with N hm hn
  apply le_of_mul_le_mul_right _ (log_pos (by exact_mod_cast hn : (1:ℝ)<N))
  rw [mul_assoc, identity hn]
  have h4 : 0 ≤ log 4 := log_nonneg (by norm_num)
  have hr := (transfer N A).trans (mul_le_mul_of_nonneg_left hm (by positivity))
  linarith only [hr]

theorem fromBallot (walk : Ballot) :
    (∀ A : ℝ, 1 < A → OrderReal (exceptions A) ∧ OrderReal (separated A)) ∧
    (∀ d : ℝ, 0 < d → OrderReal (quiet d)) :=
  discrete walk StefGrid.decay_verified

#print axioms upper_verified
#print axioms fromBallot
end StefPrime
