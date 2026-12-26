import PairEnergyEmbed
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! Pack the placements for all (l,f,d) at once. The start recovers
the three indices, then the affine embedding recovers the quadruple. -/
namespace PairEnergy
open Finset
open scoped Classical
noncomputable section
variable {q Q Z H l f d x y : ℕ} {A L : Finset ℕ} {t : ZMod q} {h : ℕ → ℕ}

abbrev Source := Σ _ : ℕ, Σ _ : ℕ, ℕ × Quad

def source (q Z : ℕ) (L A : Finset ℕ) (h : ℕ → ℕ) : Finset Source :=
  L.sigma fun l => (Ico 1 l).sigma fun f => range Z ×ˢ relevant h (part q l f A)

def pack (q : ℕ) (w : Source) : Quad × ℕ :=
  (mapQuad (embed q w.1 w.2.1 w.2.2.1) w.2.2.2, start q w.1 w.2.1 w.2.2.1)

lemma source_mem {n : Quad} :
    (⟨l,f,d,n⟩ : Source) ∈ source q Z L A h ↔
    l ∈ L ∧ f ∈ Ico 1 l ∧ d < Z ∧ n ∈ relevant h (part q l f A) := by
  simp only [source,mem_sigma,mem_product,mem_range]

lemma occupied {n : Quad} (pr : 1 < l) (co : q.Coprime l)
    (nd : ∀ x ∈ A, l.Coprime x) (hn : n ∈ relevant h (part q l f A)) :
    l.Coprime f := by
  have pair := (mem_product.mp (relevant_sub hn)).1
  obtain ⟨ha,eq⟩ := mem_filter.mp (mem_product.mp pair).1
  rw [← eq]
  exact tag_coprime pr co (nd _ ha)

lemma pack_inj (gap : 8*Q^2*Z < q) (aux : ∀ l ∈ L, 1 < l ∧ Q < l ∧ l ≤ 2*Q ∧ q.Coprime l)
    (nd : ∀ l ∈ L, ∀ x ∈ A, l.Coprime x) (h : ℕ → ℕ) : Set.InjOn (pack q) ↑(source q Z L A h) := by
  rintro ⟨l,f,d,n⟩ a ⟨l',f',d',m⟩ b eq
  obtain ⟨hl,_,hd,hn⟩ := source_mem.mp a
  obtain ⟨hl',_,hd',hm⟩ := source_mem.mp b
  obtain ⟨pr,lo,hi,co⟩ := aux l hl
  obtain ⟨pr',lo',hi',co'⟩ := aux l' hl'
  have e : start q l f d = start q l' f' d' := congrArg Prod.snd eq
  obtain ⟨rfl,rfl,rfl⟩ := start_inj gap lo hi (occupied pr co (nd l hl) hn) hd
    lo' hi' (occupied pr' co' (nd l' hl') hm) hd' e
  have same : n = m := mapQuad_inj (embed_on pr co A f d)
    (relevant_sub hn) (relevant_sub hm) (congrArg Prod.fst eq)
  rw [same]

lemma pack_bound (gap : 8*Q^2*Z < q) (aux : ∀ l ∈ L, 1 < l ∧ Q < l ∧ l ≤ 2*Q ∧ q.Coprime l)
    (nd : ∀ l ∈ L, ∀ x ∈ A, l.Coprime x)
    (bound : ∀ x ∈ A, x ∈ Icc 1 (Q*Z)) (tu : IsUnit t)
    (sol : ∀ x ∈ A, (h x : ZMod q)*(x : ZMod q)^2 = t) :
    (∑ l ∈ L, ∑ f ∈ Ico 1 l, Z*(relevant h (part q l f A)).card) ≤ translations q Z := by
  have maps : Set.MapsTo (pack q) ↑(source q Z L A h) ↑(placements q Z) := by
    rintro ⟨l,f,d,n⟩ a
    obtain ⟨hl,hf,hd,hn⟩ := source_mem.mp a
    obtain ⟨pr,lo,hi,co⟩ := aux l hl
    exact place gap pr lo hi co bound tu sol hf hd hn
  have b := card_le_card_of_injOn _ maps (pack_inj gap aux nd h)
  simpa only [source,card_sigma,card_product,card_range,translations] using b

#print axioms pack_bound
end
end PairEnergy
