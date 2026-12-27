import SmoothTune

namespace Protected.Moment
open Finset Real Filter
noncomputable section

/-- The uniform bound on the fraction left for moduli above z.
No limit on the number or the largest size of the completing rows. -/
theorem truncate_all {A β c : ℝ} (pc : 0 < c) (ca : c < A) (lt : c*log 2 + β < 1) :
    ∀ᶠ y : ℕ in atTop, ∀ (z H : ℕ) (d a : ℕ → ℕ) (F : Finset ℕ),
    0 < z → A*(log y)^2 ≤ log z →
    (∀ i ∈ F, 1 < d i) → (∀ i ∈ F, d i ∣ H) →
    Rare d F y z y →
    (∀ q ≥ y, q.Prime → ∃ m : ℕ, Copies d F q m ∧ (m:ℝ) ≤ exp (β*log q)) →
    (∀ u : ℕ, ∃ i ∈ F, u ≡ a i [MOD d i]) →
    (vacancies d a F z H:ℝ) ≤ H * (2 * exp (-(c*log (log y)) * log y)) := by
  filter_upwards [repeated pc lt,small_smooth pc ca,eventually_ge_atTop 2] with y big small hy
  intro z H d a F zp size nz per rare caps cover
  obtain ⟨s,sp,ss,g⟩ := small z size
  have u := big H d a F nz per caps cover
  have t := (rankin sp ss hy zp rare).trans g
  rw [two_mul,mul_add]
  exact (truncate nz per z y).trans (add_le_add u (mul_le_mul_of_nonneg_left t (by positivity)))

theorem truncate_distinct {A c : ℝ} (pc : 0 < c) (ca : c < A) (lt : c*log 2 < 1) :
    ∀ᶠ y : ℕ in atTop, ∀ (z H : ℕ) (a : ℕ → ℕ) (F : Finset ℕ),
    0 < z → A*(log y)^2 ≤ log z →
    (∀ i ∈ F, 1 < i) → (∀ i ∈ F, i ∣ H) →
    (∀ u : ℕ, ∃ i ∈ F, u ≡ a i [MOD i]) →
    (vacancies id a F z H:ℝ) ≤ H * (2 * exp (-(c*log (log y))*log y)) := by
  filter_upwards [truncate_all (β := 0) pc ca (by linarith),eventually_ge_atTop 1] with y h hy
  intro z H a F zp size nz per cover
  refine h z H id a F zp size nz per ⟨by positivity, ?_⟩ ?_ cover
  · exact fun r => ((unique F y z).2 r).trans (Nat.one_le_cast.mpr hy)
  intro q _ _
  refine ⟨1,fun r => card_le_one.mpr ?_,by simp⟩
  exact fun _ hi _ hj => (mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm

#print axioms truncate_all
#print axioms truncate_distinct
end
end Protected.Moment
