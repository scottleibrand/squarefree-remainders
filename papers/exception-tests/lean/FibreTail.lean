import FibreCover

/-! Separate the early-run density into low product certificates in the prescribed class and a uniform remainder. -/
namespace ShiftGap.Price.Fibre
open Finset Real Branch Filter Early PairBound
open scoped Classical Topology
noncomputable section

variable {s t u Q A F : Finset ℕ} {n m X T L B q p j a b r d c i k : ℕ} {ε δ β C : ℝ} {S : ℕ → Prop}

theorem density (hc : c.Coprime 36) (ep : 0 < ε) (es : ε ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ L T : ℕ, 0 < T →
      α (L+6) ≤ 432*mass c L T + C/(T:ℝ)^(1-ε) := by
  obtain ⟨F,ok⟩ := Rankin.exists_good (show 1 < 1+ε by linarith)
  have cp := Rankin.cost_pos F
  refine ⟨2*Rankin.cost F^F.card,by positivity,?_⟩
  intro L T tp
  apply csSup_le (some_rate _)
  rintro _ ⟨Q,pr,rfl⟩
  let H := sample (L+6) Q
  let U := H.filter (low (L+6) T Q)
  let V := H.filter (fun n => ¬low (L+6) T Q n)
  have a : (U.card:ℝ) ≤ 432*D Q*mass c L T :=
    original hc pr (fun n h => (mem_Ioc.mp (mem_filter.mp (mem_filter.mp h).1).1).2)
      (fun n h => (mem_filter.mp h).2)
  have b := sparse_tree tp es ok pr (L+6) ∅ V (empty_subset _) (by simp [Pattern])
    (filter_subset ..) (by
      intro n hn u sub lim hit
      exact (mem_filter.mp hn).2 ⟨u,sub,lim,hit⟩)
  rw [Rankin.empty] at b
  have h : H.card = U.card + V.card := (card_filter_add_card_filter_not ..).symm
  change (H.card:ℝ)/D Q ≤ _
  rw [div_le_iff₀ (by exact_mod_cast D_pos pr : 0 < (D Q:ℝ)),h,Nat.cast_add]
  exact (add_le_add a b).trans_eq (by ring)

end
end ShiftGap.Price.Fibre
