import Rigidity.LowerOrderTilt
namespace Rigidity
open Finset Filter
open scoped Classical Topology
noncomputable section
variable {k : ℕ} {L : SplitRows k} {p : Prices k} {A B : SplitSet k}
  {π : Equiv.Perm (Slot k)} {q : BitColumn k → ℝ} {v w : Slot k}

theorem lowerMatch_entropy {X : Type} [Fintype X] {E S : X → X → Prop} {a b : X → ℝ}
    (h : ∀ g : X → ℝ, (∀ x y, E x y → g x = g y) → ∑ x, a x*g x = ∑ x, b x*g x)
    (he : Equivalence S) (hs : ∀ x y, E x y → S x y) :
    partitionEntropy a S = partitionEntropy b S := by
  have hm (x : X) : blockMass a S x = blockMass b S x := by
    simpa only [blockMass,mul_ite,mul_one,mul_zero] using h (fun y => if S x y then 1 else 0)
      (fun y z hh => by
        have h₁ : S x y ↔ S x z := ⟨fun e => he.trans e (hs _ _ hh),
          fun e => he.trans e (he.symm (hs _ _ hh))⟩
        simp [h₁])
  simp only [partitionEntropy,hm]
  exact congrArg Neg.neg (h (fun x => Real.log (blockMass b S x))
    (fun _ _ e => congrArg Real.log (blockMassEq b S he (hs _ _ e))))

theorem lowerMatch_score {a b : BitColumn k → ℝ}
    (h : ∀ g : BitColumn k → ℝ, (∀ x y, pressLetters L (B.erase v) x y → g x = g y) →
      ∑ x, a x*g x = ∑ x, b x*g x)
    (hm : ∀ i ∈ B, π v ≤ π i) (hw : w ∈ B.erase v) :
    retainedScore L π a B w = retainedScore L π b (B.erase v) w := by
  have he : keptHistory L π B w = keptHistory L π (B.erase v) w := by
    funext x y
    exact propext ⟨fun e j hj => e j (mem_of_mem_erase hj),fun e j hj hj' =>
      e j (mem_erase.mpr ⟨fun h' => (hm w (mem_of_mem_erase hw)).not_gt (by rwa [h'] at hj'),hj⟩) hj'⟩
  have hs : ∀ x y, pressLetters L (B.erase v) x y → keptHistory L π B w x y := by
    rw [he]
    exact fun _ _ e j hj _ => e j hj
  unfold retainedScore
  simp only [hw,mem_of_mem_erase hw,↓reduceIte]
  have he' : (fun x y => splitLetter L w x = splitLetter L w y ∧ keptHistory L π B w x y) =
      (fun x y => splitLetter L w x = splitLetter L w y ∧ keptHistory L π (B.erase v) w x y) := by
    rw [he]
  unfold keptHistory at he he'
  rw [←he,←he']
  exact congrArg₂ (·-·)
    (lowerMatch_entropy h (jointEquiv (fun x y => splitLetter L w x = splitLetter L w y)
      (keptHistory L π B w) ⟨fun _ => rfl,Eq.symm,Eq.trans⟩ keptHistory_equiv)
      (fun x y e => ⟨e _ hw,hs _ _ e⟩))
    (lowerMatch_entropy h keptHistory_equiv hs)

theorem lowerMatch_min (hv : v ∈ B) (hm : ∀ i ∈ B, π v ≤ π i) :
    retainedScore L π q B v = partitionEntropy q (pressLetters L B) -
      partitionEntropy q (pressLetters L (B.erase v)) := by
  have he (x y) : keptHistory L π B v x y ↔ pressLetters L (B.erase v) x y := by
    refine ⟨fun e j hj => e j (mem_of_mem_erase hj)
      (lt_of_le_of_ne (hm _ (mem_of_mem_erase hj)) (π.injective.ne (mem_erase.mp hj).1.symm)),?_⟩
    exact fun e i hi ht => e i (mem_erase.mpr ⟨fun h => ht.ne (congrArg π h.symm),hi⟩)
  simp only [retainedScore,hv,↓reduceIte]
  refine congrArg₂ (·-·) (pressEntropy_congr _ ?_) (pressEntropy_congr _ (fun x _ y _ => he x y))
  intro x _ y _
  refine ⟨fun e j hj => ?_,fun e =>
    ⟨e _ hv,(he x y).mpr (fun _ hj => e _ (mem_of_mem_erase hj))⟩⟩
  by_cases h : j = v
  · subst j; exact e.1
  exact (he x y).mp e.2 j (mem_erase.mpr ⟨h,hj⟩)

theorem exchOneStep_proof : exchOneStep := by
  intro k hk L hc π hπ A B ha hb hs v hv hm z hz μ hμ
  let i : Fin k := ⟨k-1,by omega⟩
  have hl : legalSplits L i A := ha.legal (fun j _ => mem_filter.mpr ⟨mem_univ _,j.isLt⟩)
  have h : LowerFork L i A B v :=
    ⟨hc,hl,hb,hv,fun _ ha he => hs _ hv _ ha (hπ _ _ he),
      fun _ hj he => (hm _ hj).not_gt (hπ _ _ he)⟩
  let K := h.make z hz
  rw [lowerMatch_min hv hm]
  refine ⟨K.upper hμ,K.update μ,K.legal hμ,K.match_sum μ,
    fun _ hw => lowerMatch_score (K.match_sum μ) hm hw,?_⟩
  rw [lowerMatch_min hv hm]
  exact K.attain hμ


end
end Rigidity
