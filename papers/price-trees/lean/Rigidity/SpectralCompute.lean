import Rigidity.SpectralSpace

namespace Rigidity
open Finset Real Filter
open scoped Classical Topology
noncomputable section

variable {X : Type} [TopologicalSpace X] {T : Bool → C(X,X)} {r : Bool → C(X,ℝ)}
  {s d b : ℝ}

theorem spectral_step_cont (hr : ∀ i x, 5/2 ≤ r i x) {f : X → ℝ} (hf : Continuous f) :
    Continuous (spectralStep T r s f) := by
  refine continuous_finsetSum _ fun i _ =>
    Continuous.mul ((r i).continuous.rpow continuous_const ?_) (hf.comp (T i).continuous)
  intro x
  left
  linarith [hr i x]

theorem spectral_step_pos (hr : ∀ i x, 5/2 ≤ r i x) {f : X → ℝ} (hf : ∀ x, 0 < f x)
    (x : X) : 0 < spectralStep T r s f x := by
  apply sum_pos _ univ_nonempty
  intro i _
  exact mul_pos (rpow_pos_of_pos (by linarith [hr i x]) _) (hf _)

theorem spectral_power_cont (T : Bool → C(X,X)) (hr : ∀ i x, 5/2 ≤ r i x) (s : ℝ) (n : ℕ) :
    Continuous (spectralPower T r s n) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih => exact spectral_step_cont hr ih

theorem spectral_power_pos (T : Bool → C(X,X)) (hr : ∀ i x, 5/2 ≤ r i x) (s : ℝ) (n : ℕ) :
    ∀ x, 0 < spectralPower T r s n x := by
  induction n with
  | zero => exact fun _ => zero_lt_one
  | succ n ih => exact spectral_step_pos hr ih

/-- The homogeneous finite resolvent polynomial of degree n-1. -/
def spectralTrial (T : Bool → C(X,X)) (r : Bool → C(X,ℝ)) (s b : ℝ) : ℕ → X → ℝ
  | 0 => fun _ => 0
  | n+1 => fun x => b * spectralTrial T r s b n x + spectralPower T r s n x

theorem spectral_trial_cont (hr : ∀ i x, 5/2 ≤ r i x) (n : ℕ) :
    Continuous (spectralTrial T r s b n) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih => exact (continuous_const.mul ih).add (spectral_power_cont T hr _ _)

theorem spectral_trial_pos (hr : ∀ i x, 5/2 ≤ r i x) (hb : 0 < b) (n : ℕ) (hn : 0 < n) :
    ∀ x, 0 < spectralTrial T r s b n x := by
  induction n with
  | zero => omega
  | succ n ih =>
    intro x
    rw [spectralTrial]
    refine add_pos_of_nonneg_of_pos (mul_nonneg hb.le ?_) (spectral_power_pos T hr _ _ _)
    rcases n with _|n
    · exact le_rfl
    exact (ih (by omega) _).le

theorem spectral_trial_identity (T : Bool → C(X,X)) (r : Bool → C(X,ℝ))
    (s b : ℝ) (n : ℕ) (x : X) :
    spectralStep T r s (spectralTrial T r s b n) x + b^n =
      b * spectralTrial T r s b n x + spectralPower T r s n x := by
  induction n with
  | zero => simp [spectralTrial,spectralStep,spectralPower]
  | succ n ih =>
    have e : spectralStep T r s (spectralTrial T r s b (n+1)) x =
        b * spectralStep T r s (spectralTrial T r s b n) x + spectralPower T r s (n+1) x := by
      simp only [spectralTrial,spectralPower,spectralStep,mul_add,sum_add_distrib]
      rw [mul_sum]
      exact congrArg (· + _) (sum_congr rfl fun _ _ => mul_left_comm _ _ _)
    rw [e,spectralTrial,pow_succ]
    linarith [congrArg (b * ·) ih]

theorem spectral_trial (hr : ∀ i x, 5/2 ≤ r i x) (hb : 0 < b) {n : ℕ} (hn : 0 < n)
    (h : ∀ x, spectralPower T r s n x ≤ b^n) :
    ∃ f : C(X,ℝ), (∀ x, 0 < f x) ∧ ∀ x, spectralStep T r s f x ≤ b*f x := by
  refine ⟨⟨spectralTrial T r s b n,spectral_trial_cont hr n⟩,spectral_trial_pos hr hb n hn,fun x => ?_⟩
  change spectralStep T r s (spectralTrial T r s b n) x ≤ b * spectralTrial T r s b n x
  linarith [spectral_trial_identity T r s b n x,h x]

end
end Rigidity
