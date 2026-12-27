import RepairExact

namespace Repair
open Finset Real Filter
open scoped Classical Topology
noncomputable section

open PairBound PairBound.Law PairBound.Correlation WeightedGap
variable {P A S H U : Finset ℕ} {p q n x i k a b t z r d N M L T j K : ℕ}
variable {f : Masks} {F G : Test} {B C α η X Y : ℝ}

open PairBound.Law.Far PairBound.Law.Runs
variable {D E : Record}
open ShiftGap
variable {γ ε : ℝ}

/-- A forecast with a relative and an absolute tolerance. One pair of
constants covers every interval inside every legal binary band. -/
def Good (X η : ℝ) :=
  ∀ L n N : ℕ, 1 ≤ L → 2^L ≤ n → n+N ≤ 2^(L+1) → ((n+N:ℕ):ℝ) ≤ X →
    |count n (n+N) - N*rate L| ≤ X^(-η/2)*(N*rate L) + 2*X^(1/2+4*η)

theorem bands (v : Defect.SquareCap) (ep : 0 < η) (eu : η ≤ 1/2) :
    ∀ᶠ X : ℝ in atTop, Good X η := by
  filter_upwards [uniform v factor_pos ep eu,tendsto_log_atTop.eventually (eventually_ge_atTop 1)]
    with X rd lx
  intro L n N lp lo hi nx
  rw [← exact_count lo hi]
  exact both rd lx lp lo nx

lemma compare (xp : 0 < X) {y m : ℝ} (marg : X^(1/2+γ) ≤ m)
    (h : |y-m| ≤ X^(-(2*γ/9)/2)*m + 2*X^(1/2+4*(2*γ/9))) :
    |y/m-1| ≤ 3*X^(-γ/9) := by
  have mp := (rpow_pos_of_pos xp _).trans_le marg
  rw [div_sub_one mp.ne',abs_div,abs_of_pos mp,div_le_iff₀ mp]
  have u := mul_le_mul_of_nonneg_left marg (by positivity : 0 ≤ X^(-γ/9))
  rw [← rpow_add xp,show -γ/9 + (1/2+γ) = 1/2+4*(2*γ/9) by ring] at u
  rw [show -(2*γ/9)/2 = -γ/9 by ring] at h
  linarith only [u,h]

/-- Relative accuracy once the prediction beats √X by a fixed power.
No order-multiplicity, periodic survival or prime-search hypothesis. -/
theorem crossing (v : Defect.SquareCap) (gp : 0 < γ) (gu : γ ≤ 1/2) :
    ∀ᶠ X : ℝ in atTop, ∀ L n N : ℕ,
    1 ≤ L → 2^L ≤ n → n+N ≤ 2^(L+1) → ((n+N:ℕ):ℝ) ≤ X →
    X^(1/2+γ) ≤ N*rate L →
      |count n (n+N)/(N*rate L) - 1| ≤ 3*X^(-γ/9) := by
  filter_upwards [bands v (by positivity : 0 < 2*γ/9) (by linarith),eventually_gt_atTop 0]
    with X good xp
  intro L n N lp lo hi nx marg
  exact compare xp marg (good L n N lp lo hi nx)

#print axioms bands
#print axioms crossing
end
end Repair
