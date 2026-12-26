import PairEnergyTransfer

/-! Each equal-sum quadruple retained in a part gives a placement.
On one part the affine map can be inverted coordinate by coordinate. -/
namespace PairEnergy
open Finset
open scoped Classical
noncomputable section
variable {q Q Z H l f d x y : ℕ} {A L : Finset ℕ} {t : ZMod q} {h : ℕ → ℕ}

lemma mapQuad_inj {n m : Quad} {g : ℕ → ℕ} (inj : Set.InjOn g ↑A)
    (hn : n ∈ quads A) (hm : m ∈ quads A) (e : mapQuad g n = mapQuad g m) : n = m := by
  simp only [quads,mem_product] at hn hm
  simp only [mapQuad,Prod.mk.injEq] at e
  exact Prod.ext (Prod.ext (inj hn.1.1 hm.1.1 e.1.1) (inj hn.1.2 hm.1.2 e.1.2))
    (Prod.ext (inj hn.2.1 hm.2.1 e.2.1) (inj hn.2.2 hm.2.2 e.2.2))

lemma embed_on (pr : 1 < l) (co : q.Coprime l) (A : Finset ℕ) (f d : ℕ) :
    Set.InjOn (embed q l f d) ↑(part q l f A) :=
  fun _ hx _ hy => embed_inj pr co (mem_filter.mp hx).2 (mem_filter.mp hy).2

lemma relevant_sub {n : Quad} (hn : n ∈ relevant h A) : n ∈ quads A :=
  (mem_filter.mp (mem_filter.mp hn).1).1

lemma place {n : Quad} (gap : 8*Q^2*Z < q) (pr : 1 < l)
    (lo : Q < l) (hi : l ≤ 2*Q) (co : q.Coprime l)
    (bound : ∀ x ∈ A, x ∈ Icc 1 (Q*Z)) (tu : IsUnit t)
    (sol : ∀ x ∈ A, (h x : ZMod q)*(x : ZMod q)^2 = t)
    (hf : f ∈ Ico 1 l) (dd : d < Z) (hn : n ∈ relevant h (part q l f A)) :
    (mapQuad (embed q l f d) n, start q l f d) ∈ placements q Z := by
  have near := start_lt gap lo hi (mem_Ico.mp hf).2 dd
  refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_quads.mpr ?_,mem_range.mpr near⟩,
    image_admissible (l:=l) tu (embed_on pr co A f d) ?_ hn⟩
  · change entries (mapQuad (embed q l f d) n) ⊆ _
    rw [entries_map]
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    obtain ⟨ha,tagx⟩ := mem_filter.mp (mem_quads.mp (relevant_sub hn) hx)
    exact embed_mem pr co lo dd (bound x ha) tagx
  · intro x hx
    obtain ⟨ha,tagx⟩ := mem_filter.mp hx
    exact embed_scale tu pr co tagx (sol x ha) d

#print axioms place
end
end PairEnergy
