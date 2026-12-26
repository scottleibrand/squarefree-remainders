import CutoffRare
import CutoffOrder

/-! A single fixed count and a single fixed number of omissions give
necessary conditions for simultaneous success. -/
namespace Cutoff
open Finset Real Filter Spread PowerStatement PrefixStatement CutoffStatement
open ZeroStatement (obstructs)
open scoped Classical Topology
noncomputable section
variable {L D K r m n : ℕ} {P Q : ℕ → Prop} {a b c d : ℝ}

theorem low (r : ℕ) : negligible (fun n => U r n = 0) ↔ ¬obstructs r := by
  obtain ⟨a,b,ha,hb,s⟩ := NoHit.exists_limits r
  have t := (Stopping.fail_pair ha hb s).1
  change Tendsto (firstN (noChoice r)) atTop (𝓝 0) ↔ _
  constructor
  · intro z bad
    exact ((NoHit.finite_iff s).mpr bad).ne (tendsto_nhds_unique z t)
  intro no
  have e : a = 0 := le_antisymm (le_of_not_gt (mt (NoHit.finite_iff s).mp no)) (nonneg_a s)
  rwa [e] at t

theorem high (r : ℕ) : negligible (fun n => U (H n-(r+1)) n = 0) ↔ ¬obstructs r := by
  obtain ⟨a,b,ha,hb,s⟩ := NoHit.exists_limits r
  change Tendsto (firstN (noOmission r)) atTop (𝓝 0) ↔ _
  refine ⟨fun t => (Stopping.fail_pair ha hb s).2.2.mp ⟨0,t⟩,fun no => ?_⟩
  have e : a ≤ 0 := le_of_not_gt (mt (NoHit.finite_iff s).mp no)
  have z : b ≤ 0 := (NoHit.limits_order s).2.trans e
  have t : Tendsto (fun h => DyadicStatement.block h (noOmission r)) atTop (𝓝 b) :=
    hb.congr fun h => (Stopping.emp r h).symm
  have nb : 0 ≤ b := ge_of_tendsto t (Eventually.of_forall (fun _ =>
    div_nonneg (sum_nonneg (fun _ _ => nn _)) (by positivity)))
  rw [le_antisymm z nb] at t
  exact Stopping.vanishing (fun _ => NoHit.unit _) (fun _ => nn _) t

theorem need (rare : negligible (misses L D)) : ¬obstructs L ∧ ¬obstructs (D-1) := by
  let d := (D-1)+1
  have step := either (small (L+d)) rare
  constructor
  · apply (low _).mp
    refine mono step (fun n e => ?_)
    by_cases s : H n < L+d
    · exact Or.inl s
    exact Or.inr ⟨L,le_rfl,by unfold d at s;omega,e⟩
  apply (high _).mp
  refine mono step (fun n e => ?_)
  by_cases s : H n < L+d
  · exact Or.inl s
  exact Or.inr ⟨H n-d,by omega,by unfold d at *;omega,e⟩

#print axioms high
#print axioms need

end
end Cutoff
