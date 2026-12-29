import Rigidity.Orbit

namespace Rigidity
open Finset
open scoped Classical
noncomputable section
variable {k : ℕ}

variable {L : SplitRows k} {A : SplitSet k} {π : Equiv.Perm (Slot k)}
  {p g : Prices k} {q : BitColumn k → ℝ}

def gradeLaw (L : SplitRows k) (p : Prices k) (A : SplitSet k) (g : Prices k)
    (q : BitColumn k → ℝ) : Prop :=
  q ∈ probVectors (BitColumn k) ∧ (∀ x, ¬ supportedBits L A x → q x = 0) ∧
  (∀ v ∈ A, ∀ x, q (mirror L v x) = q x) ∧
  ∀ S T : SplitSet k, S ⊆ A → (∀ v ∈ S, ∀ j ∈ T, p v < p j) →
    ∑ v ∈ S, g v ≤ obsH L q (S ∪ T) - obsH L q T

theorem grade_sum (hq : q ∈ probVectors _) (ho : ∀ i j, p i < p j → π i < π j)
    (hg : ∀ v ∈ A, g v ≤ partitionEntropy q (tailObservation L π (π v).val) -
      partitionEntropy q (tailObservation L π ((π v).val+1)))
    (S T : SplitSet k) (ha : S ⊆ A) (he : ∀ v ∈ S, ∀ j ∈ T, p v < p j) :
    ∑ v ∈ S, g v ≤ obsH L q (S ∪ T) - obsH L q T := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl|hne
    · simp
    obtain ⟨v,hv,hmin⟩ := S.exists_min_image π hne
    let D := S.erase v ∪ T
    have hD : D ⊆ S ∪ T := union_subset_union (erase_subset _ _) Subset.rfl
    have hj (i) (hi : i ∈ D) : π v < π i := by
      rcases mem_union.mp hi with h|h
      · exact lt_of_le_of_ne (hmin i (mem_erase.mp h).2) (π.injective.ne (mem_erase.mp h).1.symm)
      exact ho v i (he v hv i h)
    let B := fun x y => splitLetter L v x = splitLetter L v y
    have h := conditioning_nonnegative_law q hq.1 B (sees L D)
      (tailObservation L π ((π v).val+1)) ⟨fun _ => rfl,fun h => Eq.symm h,fun a b => Eq.trans a b⟩
        (sees_equiv ..) (tail_equiv ..) (fun _ _ h i hi => h _ (hj i hi))
    have e : joint B (tailObservation L π ((π v).val+1)) = tailObservation L π (π v).val := by
      funext x y
      refine propext ⟨fun h i hi => ?_,fun h => ⟨h _ le_rfl,fun i hi => h i (by omega)⟩⟩
      rcases (show π v ≤ π i from hi).eq_or_lt with h'|h'
      · obtain rfl := π.injective h'
        exact h.1
      exact h.2 i h'
    have e' : joint B (sees L D) = sees L (S ∪ T) := by
      funext x y
      refine propext ⟨fun h i hi => ?_,fun h =>
        ⟨h v (mem_union_left _ hv),fun i hi => h _ (hD hi)⟩⟩
      by_cases h' : i = v
      · subst i; exact h.1
      exact h.2 i (by simp [D,h']; exact mem_union.mp hi)
    rw [e,e'] at h
    have hi := ih (S.erase v) (erase_ssubset hv) ((erase_subset _ _).trans ha)
      (fun i hi => he i (mem_of_mem_erase hi))
    rw [← add_sum_erase _ _ hv]
    unfold obsH at *
    unfold D at h
    linarith [hg v (ha hv)]

theorem grade_orbit {i : Fin k} (hc : canonicalRows L) (ha : legalSplits L i A)
    (hp : p ∈ conePrices L) (hp' : ∀ j, 0 < p j)
    (ho : ∀ i j, p i < p j → π i < π j) (hq : q ∈ probVectors _) :
    gradeLaw L p A (retainedScore L π q A) (orbitLaw L A π q) := by
  have he (j u) (h : splitAncestor L j u) : π j < π u :=
    ho _ _ (by linarith [hp.2 j u h,hp' j])
  have ht : orbitLaw L A π q ∈ probVectors _ :=
    mixed_prob orbitWeight_prob (fun _ => pushed_prob _ hq)
  refine ⟨ht,?_,fun _ hv x => orbit_invariant hc ha he q hv x,
    grade_sum ht ho (fun v hv => orbit_tail hc ha hq π v hv)⟩
  intro x h
  refine sum_eq_zero fun e _ => mul_eq_zero_of_right _ (sum_eq_zero fun y hy => ?_)
  simp only [mem_filter] at hy
  have hy' := hy.2
  apply (h ?_).elim
  rw [← hy']
  apply e.property.1
  intro j hj
  simp [retainedBits_eq hc ha,hj]

theorem grade_mix {I : Type} [Fintype I] {w : I → ℝ} (hw : w ∈ probVectors _)
    {f : I → Prices k} {z : I → BitColumn k → ℝ} (h : ∀ i, gradeLaw L p A (f i) (z i)) :
    gradeLaw L p A (mixLaw w f) (mixLaw w z) := by
  refine ⟨mixed_prob hw (fun i => (h i).1),fun x hx =>
    sum_eq_zero fun i _ => mul_eq_zero_of_right _ ((h i).2.1 _ hx),
    fun v hv x => sum_congr rfl fun i _ => by rw [(h i).2.2.1 v hv x],?_⟩
  intro S T hS he
  unfold mixLaw
  rw [sum_comm]
  refine le_trans ?_ (conditional_mix w hw.1 z (fun i => (h i).1.1) (fun i => (h i).1.2)
    (sees L (S ∪ T)) (sees L T) (sees_equiv ..) (sees_equiv ..)
    (fun _ _ hh j hj => hh j (mem_union_right _ hj)))
  simp only [← mul_sum]
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ((h i).2.2.2 S T hS he) (hw.1 i)

theorem grade_law_exists {i : Fin k} (hc : canonicalRows L) (ha : legalSplits L i A)
    (hp : p ∈ conePrices L) (hp' : ∀ j, 0 < p j)
    {h : SplitSet k → Prices k} (hh : h ∈ retainedMixture L p i) :
    ∃ q, gradeLaw L p A (h A) q := by
  obtain ⟨J,_,f,w,hf,_,hw,hs,he⟩ := eq_pos_convex_span_of_mem_convexHull hh
  have hex (j : J) : ∃ q, gradeLaw L p A (f j A) q := by
    obtain ⟨π,q,ho,hq,_,hj⟩ := hf ⟨j,rfl⟩
    rw [hj]
    exact ⟨_,grade_orbit hc ha hp hp' ho hq.1⟩
  choose z hz using hex
  have ht := grade_mix (show w ∈ probVectors J from ⟨fun j => (hw j).le,hs⟩) hz
  have e : mixLaw w (fun j => f j A) = h A := by
    rw [← he]
    funext v
    simp [mixLaw,Finset.sum_apply]
  rw [e] at ht
  exact ⟨_,ht⟩

end
end Rigidity
