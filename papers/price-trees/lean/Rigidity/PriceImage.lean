import Rigidity.PriceRoot
namespace Rigidity
open Finset Real Filter
open scoped Classical Topology
noncomputable section
variable {k m n : ℕ} {L : SplitRows k} {p q : Prices k} {W : Slot k → List Bool}
  {z d R : ℝ}
variable {M : SplitRows m} {V : Slot m → List Bool} {A : SplitSet m} {u : List Bool}
  {f : Slot m → Slot k} {i j : Slot m}

theorem price_image_ideal (h : SpectralLabels L W) (g : SpectralLabels M V)
    (ha : lowerIdeal M A) (hf : ∀ i ∈ A, W (f i) = u ++ V i)
    {a : Slot k} (e : W a = u) :
    memoryIdeal L a (A.image f) ∧ A.image f ⊆ memoryTree L a := by
  constructor
  · intro j hj i hi hji
    obtain ⟨l,hl,rfl⟩ := mem_image.mp hj
    have hp : u <+: W i := by
      rw [←e]
      rcases memoryTree_mem.mp hi with rfl|hi
      · exact List.prefix_rfl
      exact ((h.ancestor _ _).mp hi).1
    obtain ⟨v,hv⟩ := hp
    obtain ⟨s,hs⟩ := ((h.ancestor _ _).mp hji).1
    rw [hf l hl,←hv,List.append_assoc] at hs
    obtain ⟨t,ht,he⟩ := price_prefix_repr g ha hl (v:=v) ⟨s,List.append_cancel_left hs⟩
    exact mem_image.mpr ⟨t,ht,h.inj (by rw [hf t ht,he,hv])⟩
  intro j hj
  obtain ⟨l,hl,rfl⟩ := mem_image.mp hj
  apply memoryTree_mem.mpr
  by_cases hn : f l = a
  · exact Or.inl hn
  exact Or.inr ((h.ancestor _ _).mpr ⟨⟨V l,by rw [e,hf _ hl]⟩,Ne.symm hn⟩)

theorem price_all_inside (hk : 2 ≤ k) (hm : 2 ≤ m)
    (h : SpectralLabels L W) (g : SpectralLabels M V)
    (hp : SharpSeries L 1 p) {x : PriceBox} (hg : priceGraft W p x)
    (ha : lowerIdeal M A) (hn : A.Nonempty)
    (hin : ∀ i ∈ A, ∃ j, W j = u ++ V i) :
    log 3 - 1 ≤ lowerSurplus M A (fun i => priceAt (priceShift u x) (V i)) := by
  let i : Slot m := ⟨0,by omega⟩
  have hi := price_root_mem g ha hn (i:=i) rfl
  obtain ⟨a,e⟩ := hin i hi
  rw [price_zero g (i:=i) rfl,List.append_nil] at e
  have aux (j : Slot m) : ∃ t, j ∈ A → W t = u ++ V j := by
    by_cases hj : j ∈ A
    · exact (hin j hj).imp (fun _ he _ => he)
    exact ⟨a,fun h => (hj h).elim⟩
  choose f hf using aux
  obtain ⟨hb,hs⟩ := price_image_ideal h g ha hf e
  have ham : a ∈ A.image f :=
    mem_image.mpr ⟨i,hi,h.inj (by rw [hf _ hi,price_zero g (i:=i) rfl,List.append_nil,e])⟩
  have h₁ := memory_root hp hk h.canonical a _ hb hs ham
  have h₂ := priceCopy_surplus (p:=p) (b:=fun i => priceAt (priceShift u x) (V i))
    h g ha hf e (hp.cone.1 a) (fun j hj => by
      rw [←e]; exact priceGraft_at h hg (by rw [hf _ hj,e]))
  rw [mul_comm] at h₁
  exact le_of_mul_le_mul_left (h₁.trans h₂) (hp.cone.1 a)


end
end Rigidity
