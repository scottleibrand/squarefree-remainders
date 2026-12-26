import PrefixSample

/-! A finite cutoff bounds the total error of the zero indicators. Its cheapest witness suffices at every height. -/
namespace Stopping
open BinaryLayer hiding block
open Finset Representation Spread PowerStatement JointStatement ScreenStatement DyadicStatement
open PrefixStatement Filter
open DyadicEdge (box)
open scoped Topology Classical
noncomputable section
variable {h k B C i j n t r m T d L b w N M : ℕ} {s : Finset ℕ}
variable {x y : ℕ} {a z ε η δ R : ℝ}
variable {f : ℝ → ℝ} {g : ℕ → ℝ}

open NoHit (silent blank raw bracketed bottom)

lemma omission (lt : i < 2^h) (r : ℕ) : H (input h i)-(r+1) = h-r := by
  rw [DyadicEdge.ht lt];omega

lemma emp (r h : ℕ) : block h (noOmission r) = ZeroStatement.late r h := by
  rw [ZeroStatement.late,block,block]
  congr 1
  refine sum_congr rfl fun i hi => ?_
  rw [noOmission,omission (mem_range.mp hi)]

lemma disc (B h k : ℕ) :
    box h (fun i => |raw k (input h i)-blank B h k (input h i)|) =
      block h (raw k) - block h (blank B h k) := by
  obtain ⟨_,q⟩ := NoHit.account_blank B h k
  rw [box,block,block,← sub_div,← sum_sub_distrib]
  exact congrArg (fun a : ℝ => a/(2:ℝ)^h)
    (sum_congr rfl fun i hi => abs_of_nonneg (sub_nonneg.mpr (q i (mem_range.mp hi)).1))

lemma choose_zero (c : bracketed r a z)
    (lim : Tendsto (ZeroStatement.early r) atTop (𝓝 a)) :
    Tendsto (firstN (noChoice r)) atTop (𝓝 a) := by
  refine grid (fun _ => NoHit.unit _) lim ?_
  intro d b _ lt
  refine through lt (fun ε ep => ?_)
  obtain ⟨B,low,l⟩ := (NoHit.small (half_pos ep)).exists
  have cy := common_cycle B
  have near := c B _ low cy
  rw [NoHit.early_eq cy] at near
  refine ⟨fun h i => silent B r (input h i),bottom B r,modulus B,?_,?_,?_⟩
  · rw [abs_of_nonneg (sub_nonneg.mpr near.1)]
    linarith only [ep,near.2.1,l]
  · filter_upwards [NoHit.uniform low (half_pos ep),eventually_ge_atTop
      (r*(modulus B).totient)] with h u m
    have e : discrepancy (noChoice r) (fun h i => silent B r (input h i)) h =
        block h (raw r) - block h (blank B h r) := by
      rw [← disc,discrepancy,box,box]
      refine congrArg (fun t : ℝ => t/(2:ℝ)^h) (sum_congr rfl fun i hi => ?_)
      rw [NoHit.early_formula cy m (mem_range.mp hi)]
      rfl
    rw [e]
    linarith only [l,(u r).2]
  exact Eventually.of_forall (fun w => falling (silent B r) B (fun _ => NoHit.unit _)
    (fun x => by rw [silent,silent,NoHit.poss_eq r (Nat.mod_modEq _ _)]) lt w)

lemma late_disc (low : 2 ≤ B) (r : ℕ) (ep : 0 < ε) :
    ∀ᶠ h in atTop, discrepancy (noOmission r)
      (fun h i => blank B h (h-r) (input h i)) h ≤ ZeroStatement.loss B + ε := by
  filter_upwards [NoHit.uniform low ep] with h u
  have e : discrepancy (noOmission r) (fun h i => blank B h (h-r) (input h i)) h =
      block h (raw (h-r)) - block h (blank B h (h-r)) := by
    rw [← disc,discrepancy,box,box]
    refine congrArg (fun t : ℝ => t/(2:ℝ)^h) (sum_congr rfl fun i hi => ?_)
    rw [noOmission,omission (mem_range.mp hi)]
    rfl
  rw [e]
  linarith only [(u (h-r)).2]

#print axioms choose_zero
#print axioms late_disc

end
end Stopping
