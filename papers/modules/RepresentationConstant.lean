import RepresentationMean
import RepresentationEuler

namespace Representation
open Finset Real Filter Spread Spread.Binary ShiftGap ShiftGap.Rankin ShiftGap.Orders PairBound
open scoped Classical
noncomputable section
variable {q r m k j B D L n a b R T X : ℕ} {δ η ε C : ℝ} {S : Finset ℕ} {w : List ℕ}

/-! The constant as k grows. The number of powers is still fixed
before the endpoint X tends to infinity. -/
open scoped Topology

theorem constant : constantClaim := by
  intro η hp
  have dp : 0 < η/6 := by positivity
  obtain ⟨K,kp,uniform,typical⟩ := refined
  obtain ⟨D,cutoff⟩ := uniform _ dp
  obtain ⟨B,ge,close⟩ := ((eventually_ge_atTop D).and
    ((Metric.tendsto_nhds.mp expected_limit) (η/6) dp)).exists
  rw [Real.dist_eq] at close
  obtain ⟨j,hi⟩ := finite_mix B dp
  refine ⟨max K j,kp.trans_le (le_max_left ..),?_⟩
  intro k big
  have kg := (le_max_left ..).trans big
  have jg := (le_max_right ..).trans big
  have near (n : ℕ) (h : Odd n) :
      |limitModel k n - 8/π^2| ≤ η/2 := by
    have e := cutoff B ge _ (common_cycle B) k kg n h
    have s := hi k jg n
    rw [abs_sub_le_iff] at s e ⊢
    have d := abs_sub_le_iff.mp close.le
    constructor <;> linarith
  refine ⟨fun n h => (near n h).trans (by linarith),?_⟩
  have mono (F G : ℕ → Prop) (g : ∀ n, G n → F n)
      (h : negligible F) : negligible G := by
    intro ε ep
    obtain ⟨C,cp,bd⟩ := h ε ep
    refine ⟨C,cp,fun X xp => le_trans ?_ (bd X xp)⟩
    apply Nat.cast_le.mpr
    apply card_le_card
    intro n hn
    exact mem_filter.mpr ⟨(mem_filter.mp hn).1,g n (mem_filter.mp hn).2⟩
  have h := typical k kg (η/2) (by positivity)
  apply mono _ _ _ h
  rintro n ⟨odd,bad⟩
  exact ⟨odd,by
    linarith only [bad,near n odd,abs_sub_le (actual k n) (limitModel k n) (8/π^2)]⟩

end
end Representation
