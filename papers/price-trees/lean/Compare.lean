import LocalCost

/-! A pointwise bound for all selected blocks at one clock value.
No selection of measurable pairs of incomparable cuts is required. -/

namespace Ties
open Finset
noncomputable section
variable {X B : Type} [DecidableEq X] [Fintype B] {m K : ℕ}
abbrev Sample (m K : ℕ) := Choice m × Fin K
abbrev PairIndex (m K : ℕ) := Sample m K × Sample m K

namespace Ledger
variable (Q : Ledger X B)

/-- A local readout can discard any subset of the ambient region. -/
theorem find_pair (a : Sample m K → Finset X) {z : Finset X} {v : B}
    (hz : z ⊆ Q.region v) (big : (#z+1)^K < 2^m)
    (read : Function.Injective (fun α : Choice m => fun k : Fin K => a (α,k) ∩ z)) :
    ∃ p : PairIndex m K, Cross (a p.1 ∩ Q.region v) (a p.2 ∩ Q.region v) := by
  obtain ⟨r,s,i,j,h₁,h₂⟩ := crossing _ (fun _ _ => card_le_card inter_subset_right) read big
  have mono {w w' : Finset X} (hw : w ∩ Q.region v ⊆ w' ∩ Q.region v) :
      w ∩ z ⊆ w' ∩ z := by
    intro x hx
    obtain ⟨hx,hxz⟩ := mem_inter.mp hx
    exact mem_inter.mpr ⟨(mem_inter.mp (hw (mem_inter.mpr ⟨hx,hz hxz⟩))).1,hxz⟩
  exact ⟨((r,i),(s,j)),fun h => h₁ (mono h),fun h => h₂ (mono h)⟩

theorem simultaneous (a : Sample m K → Finset X)
    (ha : ∀ i, Q.legal (a i)) (z : B → Finset X) (x : B → ℝ)
    (hz : ∀ v, 0 < x v → z v ⊆ Q.region v)
    (big : ∀ v, 0 < x v → (#(z v)+1)^K < 2^m)
    (read : ∀ v, 0 < x v → Function.Injective
      (fun α : Choice m => fun k : Fin K => a (α,k) ∩ z v))
    (rate : ∀ v, 0 < x v → ∀ i j,
      Cross (a i ∩ Q.region v) (a j ∩ Q.region v) →
      x v ≤ (Q.loss v).d ((a i ∩ a j) ∩ Q.region v) / 5) :
    ∑ v, x v ≤ ∑ p : PairIndex m K, (Q.cost (a p.1) + Q.cost (a p.2)) := by
  calc
    _ ≤ ∑ v, ∑ p : PairIndex m K, Q.charge v (a p.1) (a p.2) := by
      apply sum_le_sum
      intro v _
      have nn (p : PairIndex m K) (_ : p ∈ (univ : Finset (PairIndex m K))) :
          0 ≤ Q.charge v (a p.1) (a p.2) := (Q.pay v (ha _) (ha _)).1
      by_cases pos : 0 < x v
      · obtain ⟨p,hp⟩ := Q.find_pair a (hz v pos) (big v pos) (read v pos)
        exact ((rate v pos _ _ hp).trans ((Q.pay v (ha _) (ha _)).2 hp)).trans
          (single_le_sum nn (mem_univ p))
      · exact (not_lt.mp pos).trans (sum_nonneg nn)
    _ ≤ _ := by
      rw [sum_comm]
      exact sum_le_sum (fun _ _ => Q.aggregate (ha _) (ha _))

end Ledger

#print axioms Ledger.simultaneous
end
end Ties
