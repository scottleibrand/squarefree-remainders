import Timing

/-! Recover a bit from two balanced conditional-entropy rows.
The budget tolerates errors both near time zero and on every other
stage. The number of samples is independent of the global horizon. -/

namespace Ties
open Finset MeasureTheory
noncomputable section

structure Trace (H : ℝ) where
  g : ℝ → ℝ
  int : Integrable g
  area : ∫ u, g u = 0
  bound : ∀ u, |g u| ≤ 1
  outside : ∀ u, u ≤ 0 ∨ H < u → g u = 0

structure PulseData (J K : ℕ) (t : ℝ) where
  a : ℝ
  b : ℝ
  ε : ℝ
  H : ℝ
  δ : ℝ
  η : ℝ
  gap : 0 < t
  start : 0 < ε
  early : ε ≤ a
  width : a ≤ b
  last : b ≤ H
  time : H ≤ K*t
  tol : 0 ≤ δ
  mag : 0 ≤ η
  high : η ≤ 1
  room : 3*ε + H*δ + 6*J*t < (b-a)*η

variable {X : Type} [DecidableEq X] {J K : ℕ} {t : ℝ}

theorem sampled_gap (D : PulseData J K t) (g₁ g₀ : Trace D.H)
    {Z : Finset X} {A A' : X → ℝ} {S S' : ℝ → Finset X}
    (hs : Until S A) (hs' : Until S' A')
    (equal : ∀ k : Fin K, S (clock k*t) ∩ Z = S' (clock k*t) ∩ Z)
    (good : ∀ u ∈ Set.Icc D.ε D.H, S u ∩ Z = S' u ∩ Z →
        pulse D.a D.b D.η u ≤ g₁.g u - g₀.g u + D.δ) (u : ℝ) :
    pulse D.a D.b D.η u ≤ g₁.g u - g₀.g u +
      pulse 0 D.ε 3 u + pulse 0 D.H D.δ u + lateCost Z A t u + lateCost Z A' t u := by
  have n₁ := late_nonneg Z A t u
  have n₂ := late_nonneg Z A' t u
  have n₃ := pulse_nonneg 0 D.ε (show (0:ℝ) ≤ 3 by norm_num) u
  have n₄ := pulse_nonneg 0 D.H D.tol u
  by_cases out : u ≤ 0 ∨ D.H < u
  · have e : u ∉ Set.Icc D.a D.b := by
      intro e
      rcases out with h|h
      · exact (D.start.trans_le (D.early.trans e.1)).not_ge h
      · exact h.not_ge (e.2.trans D.last)
    rw [g₁.outside u out,g₀.outside u out,pulse,Set.indicator_of_notMem e]
    linarith
  push Not at out
  have low := (abs_le.mp (g₁.bound u)).1
  have up := (abs_le.mp (g₀.bound u)).2
  have bd := (pulse_bound D.a D.b D.mag u).trans D.high
  by_cases ht : D.ε ≤ u
  · by_cases e : S u ∩ Z = S' u ∩ Z
    · have h := good u ⟨ht,out.2⟩ e
      have p : pulse 0 D.H D.δ u = D.δ :=
        Set.indicator_of_mem (show u ∈ Set.Icc 0 D.H from ⟨out.1.le,out.2⟩) _
      linarith
    · linarith [any_exit hs hs' D.gap out.1 (out.2.trans D.time) equal e]
  · have p : pulse 0 D.ε 3 u = 3 :=
      Set.indicator_of_mem (show u ∈ Set.Icc 0 D.ε from ⟨out.1.le,(not_le.mp ht).le⟩) _
    linarith

theorem distinguish (D : PulseData J K t) (g₁ g₀ : Trace D.H)
    {Z : Finset X} {A A' : X → ℝ} {S S' : ℝ → Finset X}
    (hz : #Z ≤ J) (hs : Until S A) (hs' : Until S' A')
    (good : ∀ u ∈ Set.Icc D.ε D.H, S u ∩ Z = S' u ∩ Z →
        pulse D.a D.b D.η u ≤ g₁.g u - g₀.g u + D.δ) :
    ¬ ∀ k : Fin K, S (clock k*t) ∩ Z = S' (clock k*t) ∩ Z := by
  intro equal
  obtain ⟨ha,ea⟩ := late_area Z A D.gap.le
  obtain ⟨hb,eb⟩ := late_area Z A' D.gap.le
  have h₁ := (g₁.int.sub g₀.int).add (pulse_hasIntegral 0 D.ε 3)
  have h₂ := h₁.add (pulse_hasIntegral 0 D.H D.δ)
  have h := integral_mono (pulse_hasIntegral D.a D.b D.η) ((h₂.add ha).add hb)
    (sampled_gap D g₁ g₀ hs hs' equal good)
  rw [pulse_area D.width,integral_add' (h₂.add ha) hb,integral_add' h₂ ha,
    integral_add' h₁ (pulse_hasIntegral _ _ _),integral_add' (g₁.int.sub g₀.int)
      (pulse_hasIntegral _ _ _), integral_sub' g₁.int g₀.int, g₁.area,g₀.area,
    pulse_area D.start.le, pulse_area (((D.start.le.trans D.early).trans D.width).trans D.last),
    ea,eb] at h
  have hC : (#Z:ℝ) ≤ J := by exact_mod_cast hz
  linarith [D.room,mul_le_mul_of_nonneg_right hC D.gap.le]

#print axioms distinguish
end
end Ties
