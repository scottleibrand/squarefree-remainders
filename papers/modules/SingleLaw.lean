import SingleEstimate

/-! The same two finite models work through the boundary r=0. -/
namespace SingleOmission
open Stopping
open BinaryLayer hiding block good
open Finset Representation Spread PowerStatement JointStatement ScreenStatement DyadicStatement
open PrefixStatement Filter
open DyadicEdge DyadicLaw
open scoped Topology Classical
noncomputable section
variable {h k B C i j n t r m T d L b w N M : ℕ} {s : Finset ℕ}
variable {x y : ℕ} {a z ε η δ R : ℝ}
variable {f : ℝ → ℝ} {g : ℕ → ℝ}

lemma all_approx (ok : DyadicLaw.good f R) (r : ℕ) (bp : 0 < B)
    (cy : cycle B T) (m : ℕ) (ep : 0 < η) :
    ∀ᶠ h : ℕ in atTop,
      |early r h f - lowerModel B T r f| ≤ 5*R/B + η ∧
      |late r h f - upperModel B T r m f| ≤ 5*R/B + 1/(2:ℝ)^m + η := by
  filter_upwards [all_estimates ok r bp cy (half_pos ep),eventually_ge_atTop m,
    NoHit.powDecay (modulus B) (half_pos ep),
    NoHit.powDecay ((m:ℝ)*modulus B) (half_pos ep)] with h a mh u v
  constructor
  · change |block h (takePowers r f) - _| ≤ _
    have d := (distance _ _ h).trans a.1
    refine (abs_sub_le _ _ _).trans ((add_le_add d (lower_box cy ok h r)).trans ?_)
    linarith only [u]
  rw [← block_eq]
  have d := (distance _ _ h).trans a.2
  refine (abs_sub_le _ _ _).trans ((add_le_add d (upper_box cy ok mh r)).trans ?_)
  linarith only [v]

lemma all_laws (ok : DyadicLaw.good f R) (r : ℕ) : ∃ a b, laws r f a b ∧ control r f R a b := by
  have ap (ε : ℝ) (ep : 0 < ε) :
      ∃ c d, ∀ᶠ h in atTop, |early r h f-c| ≤ ε ∧ |late r h f-d| ≤ ε := by
    obtain ⟨N,ge,u,v⟩ := (cutoff R (show 0 < ε/3 by positivity)).exists
    refine ⟨lowerModel N (modulus N).totient r f,upperModel N (modulus N).totient r N f,?_⟩
    filter_upwards [all_approx ok r (show 0 < N by omega) (common_cycle N) N
      (show 0 < ε/3 by positivity)] with h m
    exact ⟨m.1.trans (by linarith only [u,ep]),m.2.trans (by linarith only [u,v])⟩
  obtain ⟨a,ha⟩ := converges (fun h => early r h f) (by
    intro ε ep
    obtain ⟨c,d,b⟩ := ap ε ep
    exact ⟨c,b.mono fun _ t => t.1⟩)
  obtain ⟨b,hb⟩ := converges (fun h => late r h f) (by
    intro ε ep
    obtain ⟨c,d,b⟩ := ap ε ep
    exact ⟨d,b.mono fun _ t => t.2⟩)
  refine ⟨a,b,⟨ha,hb⟩,fun B T m bp cy => ?_⟩
  constructor
  · exact le_of_forall_pos_le_add fun ε ep =>
      le_of_tendsto (ha.sub_const (lowerModel B T r f)).abs
        ((all_approx ok r bp cy m ep).mono fun _ t => t.1)
  exact le_of_forall_pos_le_add fun ε ep =>
    le_of_tendsto (hb.sub_const (upperModel B T r m f)).abs
      ((all_approx ok r bp cy m ep).mono fun _ t => t.2)

#print axioms all_laws

end
end SingleOmission
