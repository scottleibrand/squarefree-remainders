import ZeroCost

/-! The two zero frequencies exist and their finite approximations have one-sided errors. -/
namespace NoHit
open BinaryLayer hiding block
open Finset Representation Spread PowerStatement JointStatement ScreenStatement DyadicStatement
open ZeroStatement (miss)
open Filter
open DyadicLaw (avg)
open scoped Topology Classical
noncomputable section
variable {h k B C i j n t a r m T : ℕ} {s : Finset ℕ} {η δ : ℝ}
variable {f : ℕ → ℕ} {x y p : ℕ}

open ZeroStatement (early late earlyModel lateModel loss)

def bracketed (r : ℕ) (a b : ℝ) := ∀ B T, 2 ≤ B → cycle B T →
  earlyModel B T r ≤ a ∧ a ≤ earlyModel B T r + loss B ∧
  lateModel B T r ≤ b ∧ b ≤ lateModel B T r + loss B

lemma near (low : 2 ≤ B) (cy : cycle B T) (r : ℕ) (ep : 0 < η) :
    ∀ᶠ h in atTop, earlyModel B T r ≤ early r h + η ∧
      early r h ≤ earlyModel B T r + loss B + η ∧
      lateModel B T r ≤ late r h + η ∧
      late r h ≤ lateModel B T r + loss B + η := by
  filter_upwards [both_cost cy (half_pos ep) r,uniform low (half_pos ep)] with h z u
  change _ ≤ block h (raw r) + η ∧ block h (raw r) ≤ _ ∧
    _ ≤ block h (raw (h-r)) + η ∧ block h (raw (h-r)) ≤ _
  exact ⟨by linarith only [ep,(abs_le.mp z.1).1,(u r).1],
    by linarith only [(abs_le.mp z.1).2,(u r).2],
    by linarith only [ep,(abs_le.mp z.2).1,(u (h-r)).1],
    by linarith only [(abs_le.mp z.2).2,(u (h-r)).2]⟩

lemma small (ep : 0 < η) : ∀ᶠ B in atTop, 2 ≤ B ∧ loss B < η :=
  (eventually_ge_atTop 2).and (PrimeLaw.small.eventually (gt_mem_nhds ep))

lemma exists_limits (r : ℕ) :
    ∃ a b : ℝ, Tendsto (early r) atTop (𝓝 a) ∧ Tendsto (late r) atTop (𝓝 b) ∧
      bracketed r a b := by
  have ap (ε : ℝ) (ep : 0 < ε) :
      ∃ c d, ∀ᶠ h in atTop, |early r h-c| ≤ ε ∧ |late r h-d| ≤ ε := by
    obtain ⟨B,m,l⟩ := (small (half_pos ep)).exists
    refine ⟨earlyModel B (modulus B).totient r,lateModel B (modulus B).totient r,?_⟩
    filter_upwards [near m (common_cycle _) r (half_pos ep)] with h z
    rw [abs_le,abs_le]
    exact ⟨⟨by linarith only [ep,z.1],by linarith only [l,z.2.1]⟩,
      ⟨by linarith only [ep,z.2.2.1],by linarith only [l,z.2.2.2]⟩⟩
  obtain ⟨a,ha⟩ := DyadicEdge.converges (early r) (by
    intro ε ep
    obtain ⟨c,d,b⟩ := ap ε ep
    exact ⟨c,b.mono fun _ t => t.1⟩)
  obtain ⟨b,hb⟩ := DyadicEdge.converges (late r) (by
    intro ε ep
    obtain ⟨c,d,b⟩ := ap ε ep
    exact ⟨d,b.mono fun _ t => t.2⟩)
  refine ⟨a,b,ha,hb,fun B T low cy => ?_⟩
  refine ⟨le_of_forall_pos_le_add fun δ dp => ge_of_tendsto (ha.add_const δ)
    ((near low cy r dp).mono fun _ y => y.1),?_,?_,?_⟩
  · exact le_of_forall_pos_le_add fun δ dp => le_of_tendsto ha
      ((near low cy r dp).mono fun _ y => y.2.1)
  · exact le_of_forall_pos_le_add fun δ dp => ge_of_tendsto (hb.add_const δ)
      ((near low cy r dp).mono fun _ y => y.2.2.1)
  exact le_of_forall_pos_le_add fun δ dp => le_of_tendsto hb
    ((near low cy r dp).mono fun _ y => y.2.2.2)

#print axioms exists_limits

end
end NoHit
