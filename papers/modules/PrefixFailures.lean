import PrefixStrict

/-! The ordinary density for two omissions exists exactly when there is no finite order cover. One omission always gives two distinct subsequential limits. -/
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

open ZeroStatement (obstructs)

lemma vanishing (ok : unit g) (p : ∀ n, 0 ≤ g n)
    (z0 : Tendsto (fun h => block h g) atTop (𝓝 (0:ℝ))) :
    Tendsto (firstN g) atTop (𝓝 (0:ℝ)) := by
  refine grid ok z0 (fun d b _ lt => transfer lt (fun ε ep => ?_))
  refine ⟨fun _ _ => 0,?_,?_⟩
  · filter_upwards [z0.eventually (gt_mem_nhds ep)] with h l
    simp only [discrepancy,box,sub_zero,abs_of_nonneg (p _)]
    exact l.le
  exact Eventually.of_forall (fun w => by rw [view,DyadicEdge.const_box,sub_zero,abs_zero];exact ep.le)

lemma strict (c : NoHit.bracketed r a z) (p : 0 < a) : z < a := by
  obtain ⟨B,x,_,bad⟩ := NoHit.blocked.mp ((NoHit.finite_iff c).mp p)
  have y := quantitative bad c
  have t : 0 < 2*(modulus B:ℝ) := by have := modulus_pos B;positivity
  exact sub_pos.mp (pos_of_mul_pos_right
    (lt_of_lt_of_le (by positivity) (y.1.trans y.2)) t.le)

lemma fail_pair (ha : Tendsto (ZeroStatement.early r) atTop (𝓝 a))
    (hb : Tendsto (ZeroStatement.late r) atTop (𝓝 z))
    (c : NoHit.bracketed r a z) :
    Tendsto (firstN (noChoice r)) atTop (𝓝 a) ∧
    twoStops (noOmission r) (r+1) a z ∧
    (hasMean (noOmission r) ↔ ¬obstructs r) := by
  have t0 : Tendsto (fun h => block h (noOmission r)) atTop (𝓝 z) :=
    hb.congr fun h => (emp r h).symm
  have stop := pair t0 (front_zero c)
  refine ⟨choose_zero c ha,stop,⟨fun u e => incompatible stop
    (strict c ((NoHit.finite_iff c).mpr e)) u,fun e => ?_⟩⟩
  have np : z ≤ 0 := (NoHit.limits_order c).2.trans
    (le_of_not_gt (fun p => e ((NoHit.finite_iff c).mp p)))
  have nnz : 0 ≤ z := ge_of_tendsto t0 (Eventually.of_forall (fun _ =>
    div_nonneg (sum_nonneg (fun _ _ => nn _)) (by positivity)))
  rw [le_antisymm np nnz] at t0
  exact ⟨0,vanishing (fun _ => NoHit.unit _) (fun _ => nn _) t0⟩

theorem failures : PrefixStatement.failures := by
  have eq (r : ℕ) : hasMean (noOmission r) ↔ ¬obstructs r := by
    obtain ⟨_,_,ha,hb,c⟩ := NoHit.exists_limits r
    exact (fail_pair ha hb c).2.2
  refine ⟨fun r => ?_,fun h => (eq 0).mp h NoHit.zero, (eq 1).trans (not_congr NoHit.one)⟩
  obtain ⟨a,b,ha,hb,c⟩ := NoHit.exists_limits r
  obtain ⟨l,u⟩ := NoHit.limits_order c
  obtain ⟨t,s,n⟩ := fail_pair ha hb c
  exact ⟨a,b,t,hb,s,NoHit.finite_iff c,l,u,strict c,n⟩

#print axioms failures

end
end Stopping
