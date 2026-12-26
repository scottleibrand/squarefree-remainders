import BudgetForceWindow
import BudgetForceEnds

/-! A power saving at either edge forces a finite budget floor.
At the lower edge align the input with the tested target. At the
upper edge align the small offset with its negative minus two. -/
namespace Budget
open BudgetStatement ExceptionQuestion Filter PowerStatement JointStatement
open scoped Classical
noncomputable section

private lemma input {j h r u : ℕ} (hp : 0 < h) (lo : h ≤ j)
    (odd : Odd u) (small : u ≤ 2^(h-r-1)) :
    Odd (2^j+u) ∧ H (2^j+u) = j := by
  have up : u < 2^j := small.trans_lt
    (Nat.pow_lt_pow_right (by decide : 1 < (2:ℕ)) (by omega))
  have ht : H (2^j+u) = j :=
    Nat.log_eq_of_pow_le_of_lt_pow (Nat.le_add_right ..) (by rw [pow_succ];omega)
  refine ⟨?_,ht⟩
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (hp.trans_le lo).ne'
  rw [pow_succ]
  exact (even_two.mul_left _).add_odd odd

theorem force {r : ℕ} {a b : ℝ} (rp : 1 ≤ r) (lt : a < b)
    (h : saving (Probe.total (BudgetStatement.left r b)) ∨
      saving (Probe.total (BudgetStatement.right r b))) : floorAt r a := by
  rcases le_or_gt b 0 with nonpos|bp
  · refine ⟨1,by norm_num,Eventually.of_forall fun h P _ _ x => ?_⟩
    exact (lt.le.trans nonpos).trans (by unfold score;positivity)
  rcases h with left|right
  · obtain ⟨γ,gp,ev⟩ := Force.find left r
    obtain ⟨N,large⟩ := exists_nat_gt (b*r/(b-a))
    refine ⟨γ,gp,?_⟩
    filter_upwards [ev,eventually_ge_atTop (2*r+1),eventually_ge_atTop N] with h ok big high
    intro P good cheap x
    have slack : a * h ≤ b * ((h:ℝ)-r) := by
      have t := (div_lt_iff₀ (sub_pos.mpr lt)).mp (large.trans_le (Nat.cast_le.mpr high))
      linarith only [t]
    obtain ⟨u,odd,small,congr,avoid⟩ := ok P good cheap (2^h)
      (Nat.pow_le_pow_right (by decide) (Nat.le_succ _)) (2^h) x
    obtain ⟨ord,ht⟩ := input (by omega : 0 < h) le_rfl odd small
    rw [Nat.add_comm] at congr
    exact Force.start good ord ht congr (by omega) bp.le slack
      (le_of_not_gt fun few => avoid ⟨ord,by omega,few⟩)
  obtain ⟨γ,gp,ev⟩ := Force.find right r
  refine ⟨γ,gp,?_⟩
  filter_upwards [ev,eventually_ge_atTop (2*r+1)] with h ok big
  intro P good cheap x
  obtain ⟨u,odd,small,congr,avoid⟩ := ok P good cheap (2^(h+1)) le_rfl (2+x) 0
  obtain ⟨ord,ht⟩ := input (by omega : 0 < h) (show h ≤ h+1 from Nat.le_succ _) odd small
  rw [← Nat.add_assoc] at congr
  have many : b ≤ fraction (H (2^(h+1)+u)-(r+1)) (2^(h+1)+u) :=
    le_of_not_gt fun few => avoid ⟨ord,by omega,few⟩
  rw [ht,show h+1-(r+1)=h-r by omega] at many
  exact (lt.le.trans many).trans (Force.finish good ord ht (by omega) small rfl
    (Nat.modEq_zero_iff_dvd.mp congr))

#print axioms force

end
end Budget
