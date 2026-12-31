import CapTarget
import TripleOrder

/- Cross-branch interface. Rebuild with the pinned publication modules.
No assumption about a lower construction is used by countUpper. -/
namespace TripleCount
open Real Filter Finset
noncomputable section

theorem timeUpper {β C p : ℝ} (hb : 0 ≤ β) (lt : β < 1/400)
    (hc : 0 ≤ C) (hp : 0 ≤ p) (clock : CapHistory.TimeGoal β C p) :
    Upper (price β C p) L :=
  CapHistory.upperFromTime hb lt hc hp clock

/-- Direct statement on positive integers with no three distinct
divisors d < e < f such that f < A*d. -/
theorem countUpper {β C p : ℝ} (hb : 0 ≤ β) (lt : β < 1/400)
    (hc : 0 ≤ C) (hp : 0 ≤ p) (clock : CapHistory.TimeGoal β C p)
    {A ε : ℝ} (ha : 1 < A) (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ((exceptions A N).card:ℝ) ≤
      exp (log N - price β C p N + ε * L N) := by
  obtain ⟨K,hk,boxes⟩ := upperBoxes ha
  have half := half_pos he
  filter_upwards [boxes,timeUpper hb lt hc hp clock _ (half_pos (log_pos ha)) _ half,
    logLimit.eventually (eventually_gt_atTop 0),eventually_ge_atTop 2,
    lLimit.eventually (eventually_ge_atTop (log K / (ε/2)))] with N hb' hu pl hn sk
  have pn : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  obtain ⟨P,u,v,G,fam,up⟩ := hb'
  apply le_of_mul_le_mul_right _ pl
  apply (up.trans (mul_le_mul_of_nonneg_left (hu _ _ _ _ fam) (by positivity))).trans
  rw [show K * (N:ℝ) * (log N * exp (-price β C p N + ε/2*L N)) =
      exp (log K + log N + (-price β C p N + ε/2*L N)) * log N by
        rw [exp_add (log K + log N),exp_add (log K) (log N),exp_log hk,exp_log pn]; ring]
  apply mul_le_mul_of_nonneg_right _ pl.le
  rw [exp_le_exp]
  linarith [(div_le_iff₀ half).mp sk]

theorem jointBand {β C p : ℝ} (hb : 0 ≤ β) (lt : β < 1/400)
    (hc : 0 ≤ C) (hp : 0 ≤ p) (clock : CapHistory.TimeGoal β C p)
    (lower : Lower (price β C p) L) :
    Band exceptions (fun N => log N - price β C p N) L :=
  power lower (timeUpper hb lt hc hp clock)

end
end TripleCount
#print axioms StrongPNT
#print axioms TripleCount.countUpper
#print axioms TripleCount.jointBand
