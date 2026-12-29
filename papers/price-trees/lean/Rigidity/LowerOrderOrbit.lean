import Rigidity.LowerOrderMass
import Rigidity.LowerOrderTarget
namespace Rigidity
open Finset Filter
open scoped Classical Topology
noncomputable section
variable {k : ℕ} {L : SplitRows k} {p : Prices k} {A B : SplitSet k}
  {π : Equiv.Perm (Slot k)} {q : BitColumn k → ℝ} {v w : Slot k}

variable {n j : ℕ} {τ σ : Equiv.Perm (Slot k)} {p' : Prices k}


theorem lowerOrder_grade (hk : 2 ≤ k) (hc : canonicalRows L)
    (hp : lowerCone L p) (ha : lowerIdeal L A) (hπ : ∀ i j, p i < p j → π i < π j)
    (hq : q ∈ probVectors (BitColumn k)) :
    gradeLaw L p A (retainedScore L π q A) (orbitLaw L A π q) := by
  obtain ⟨t,ht,hc'⟩ := hp.normal hk
  have h := grade_orbit hc (ha.full hk) hc' (fun j => mul_pos ht (hp.1 j))
    (fun i j h => hπ i j ((mul_lt_mul_iff_right₀ ht).mp h)) hq
  exact ⟨h.1,h.2.1,h.2.2.1,fun S T hs hst => h.2.2.2 _ _ hs (fun i hi j hj =>
    mul_lt_mul_of_pos_left (hst _ hi _ hj) ht)⟩

theorem lowerOrder_refine (hv : v ∈ A) :
    retainedScore L π q A v =
      partitionEntropy q (lowerRefine (keptHistory L π A v) (letterCode L v)) -
      partitionEntropy q (keptHistory L π A v) := by
  simp only [retainedScore,hv,↓reduceIte]
  refine congrArg₂ (·-·) (pressEntropy_congr _ fun x _ y _ => ?_) rfl
  exact and_congr letterCode_iff.symm Iff.rfl

theorem lowerOrder_tail (L : SplitRows k) (π : Equiv.Perm (Slot k)) (q : BitColumn k → ℝ)
    (v : Slot k) :
    retainedScore L π q univ v = partitionEntropy q (tailObservation L π (π v).val) -
      partitionEntropy q (tailObservation L π ((π v).val+1)) := by
  have he (x y) : keptHistory L π univ v x y ↔ tailObservation L π ((π v).val+1) x y :=
    ⟨fun h i hi => h _ (mem_univ _) hi, fun h i _ hi => h i hi⟩
  unfold retainedScore; dsimp only; rw [ite_eq_left (mem_univ _)]
  refine congrArg₂ (·-·) (pressEntropy_congr _ ?_) (pressEntropy_congr _ (fun x _ y _ => he x y))
  intro x _ y _
  refine ⟨fun h i hi => ?_,fun h =>
    ⟨h _ le_rfl,fun j _ hj => h j (show π v ≤ π j from hj.le)⟩⟩
  rcases (show π v ≤ π i from hi).eq_or_lt with e|e
  · obtain rfl := π.injective e
    exact h.1
  exact h.2 i (mem_univ _) e

theorem lowerOrder_single (hk : 2 ≤ k) (hc : canonicalRows L)
    (hp : lowerCone L p) (ha : lowerIdeal L A) (hπ : ∀ i j, p i < p j → π i < π j)
    (hq : q ∈ probVectors (BitColumn k)) (hv : v ∈ A) :
    retainedScore L π q A v ≤
      partitionEntropy (orbitLaw L A π q) (lowerRefine (keptHistory L π A v) (letterCode L v)) -
      partitionEntropy (orbitLaw L A π q) (keptHistory L π A v) := by
  have h := lowerOrder_grade hk hc hp ha hπ hq
  rw [←lowerOrder_refine hv,lowerOrder_supported h.2.1 (subset_univ A),lowerOrder_tail]
  exact orbit_tail hc (ha.full hk) hq _ _ hv


end
end Rigidity
