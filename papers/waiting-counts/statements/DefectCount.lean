import DefectCrowd

namespace Defect
open Finset Real Filter
open scoped Classical
noncomputable section
variable {B R n m p : ℕ} {J U S P : Finset ℕ} {Z Y σ ε : ℝ}
variable {X η κ C : ℝ} {K : ℕ}

def crowd (X η κ : ℝ) (S : Finset ℕ) (n : ℕ) :=
  κ*log X ≤ (eligible (pool X η) S n).card

theorem count (ep : 0 < η) (eu : η ≤ 1/2) (kp : 0 < κ) (cp : 0 < C) :
    ∀ᶠ X : ℝ in atTop, ∀ (S : Finset ℕ) (B R : ℕ), 0 < R → (R:ℝ) ≤ X →
      (S.card:ℝ) ≤ C*log X →
      (((Ioc B (B+R)).filter (crowd X η κ S)).card:ℝ) ≤ √R * X^(3*η) := by
  obtain ⟨N,b⟩ := local_count ep eu cp
  let K := max ⌈exp (1/κ)⌉₊ N
  have top : exp (1/κ) ≤ K := (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_left _ _))
  filter_upwards [eventually_ge_atTop 1, (tendsto_log_atTop.const_mul_atTop kp).eventually
    (eventually_ge_atTop (2*(K:ℝ)+2))] with X xp large
  intro S B R rp ru wide
  have all (p) (hp : p ∈ high X η K) : N < p ∧ p.Prime ∧ (p:ℝ) ≤ X^η :=
    let h := high_iff.mp hp
    ⟨lt_of_le_of_lt (le_max_right ..) h.1,h.2⟩
  refine le_trans ?_ (b X _ S B R xp rp ru wide all)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro n hn
  obtain ⟨m,d⟩ := mem_filter.mp hn
  exact mem_filter.mpr ⟨m,density_cost rp ru kp top large d⟩

#print axioms count
end
end Defect
