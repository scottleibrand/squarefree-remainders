import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Finite tree accounting, terminal law and block product for
equal subset sums. Ratios and entropy inputs are left explicit. -/
namespace Rigidity
open Finset

inductive BinaryTree where
  | leaf
  | fork (left right : BinaryTree)

variable {V : Type*}

/-- Sum the masses given by the labelling of the terminal nodes.
Each label determines the two labels at its children. -/
def treeSum (child : V → Bool → V) (mass : V → ℝ) : BinaryTree → V → ℝ
  | .leaf, x => mass x
  | .fork l r, x => treeSum child mass l (child x false) +
      treeSum child mass r (child x true)

theorem treeConservation (child : V → Bool → V) (mass : V → ℝ)
    (split : ∀ v, mass (child v false) + mass (child v true) = mass v)
    (T : BinaryTree) (x : V) :
    treeSum child mass T x = mass x := by
  induction T generalizing x with
  | leaf => rfl
  | fork l r hl hr => simp only [treeSum, hl, hr, split]

/-- The determinant equation in the four-type construction supplies
the first row missing from the three elementary substitutions. -/
theorem fourTypeVector (A B C D E F G H : ℝ) (ha : A < 1) (hh : H < 1)
    (det : (C + D*G/(1-H)) * (F + E*B/(1-A)) = 1) :
    let x := B/(1-A)
    let y := F+E*x
    let z := G*y/(1-H)
    A*x+B=x ∧ C*y+D*z=1 ∧ E*x+F=y ∧ G*y+H*z=z := by
  dsimp
  have ha' := sub_ne_zero.mpr (ne_of_gt ha)
  have hh' := sub_ne_zero.mpr (ne_of_gt hh)
  constructor
  · field_simp
    ring
  refine ⟨?_,add_comm _ _,?_⟩
  · exact Eq.trans (by ring) det
  field_simp
  ring

/-- For a piece of constant conditional entropy h the right endpoint
minimizes the total credit after the last law is held fixed. -/
theorem freezeEndpoint {u r z h b : ℝ} (hh : 0 ≤ h) (hb : 0 ≤ b)
    (hz : z ≤ r) (check : 1 < u + (1-b)*r*h) :
    1 < u + (r-z)*h + (1-b)*z*h := by
  have h0 := mul_nonneg (mul_nonneg hb (sub_nonneg.mpr hz)) hh
  linarith

/-- In a full binary tree singleton leaf children can be grouped
with the two children of their siblings. -/
theorem leafMean {s a u v : ℝ} (hs : 0 < s)
    (pair : a < s) (triple₁ : u < 27*s/100) (triple₂ : v < 27*s/100) :
    a + u + v < 3*(17*s/20) ∧ a + 7*s/10 < 2*(17*s/20) := by
  constructor <;> linarith


/-- Equal sums multiply on disjoint blocks. No stochastic input is used. -/
theorem productEqualSums (L R : Finset (Finset ℕ)) {a b : ℕ}
    (ha : ∀ u ∈ L, ∑ i ∈ u, i = a)
    (hb : ∀ v ∈ R, ∑ i ∈ v, i = b)
    (sep : ∀ u ∈ L, ∀ v ∈ R, Disjoint u v) :
    ∃ U : Finset (Finset ℕ), U.card = L.card * R.card ∧
      (∀ w ∈ U, ∑ i ∈ w, i = a+b) ∧
      (∀ w ∈ U, ∃ u ∈ L, ∃ v ∈ R, w = u ∪ v) := by
  let f : Finset ℕ × Finset ℕ → Finset ℕ := fun x => x.1 ∪ x.2
  have inj : Set.InjOn f ↑(L ×ˢ R) := by
    rintro ⟨u,v⟩ huv ⟨s,t⟩ hst he
    obtain ⟨hu,hv⟩ := mem_product.mp huv
    obtain ⟨hs,ht⟩ := mem_product.mp hst
    change u ∪ v = s ∪ t at he
    have h1 := disjoint_left.mp (sep u hu t ht)
    have h2 := disjoint_left.mp (sep s hs v hv)
    apply Prod.ext <;> ext i <;> simp only
    · have hm : i ∈ u ∨ i ∈ v ↔ i ∈ s ∨ i ∈ t := by rw [← mem_union, he,mem_union]
      exact ⟨fun h => ((hm.mp (.inl h)).resolve_right (h1 h)),
        fun h => ((hm.mpr (.inl h)).resolve_right (h2 h))⟩
    · have hm : i ∈ u ∨ i ∈ v ↔ i ∈ s ∨ i ∈ t := by rw [← mem_union, he,mem_union]
      exact ⟨fun h => ((hm.mp (.inr h)).resolve_left fun hs' => h2 hs' h),
        fun h => ((hm.mpr (.inr h)).resolve_left fun hu' => h1 hu' h)⟩
  refine ⟨(L ×ˢ R).image f, by rw [card_image_of_injOn inj, card_product], ?_, ?_⟩
  · intro w hw
    obtain ⟨⟨u,v⟩,h, rfl⟩ := mem_image.mp hw
    obtain ⟨hu,hv⟩ := mem_product.mp h
    change ∑ i ∈ u ∪ v, i = a+b
    rw [sum_union (sep u hu v hv),ha u hu,hb v hv]
  · intro w hw
    obtain ⟨⟨u,v⟩,h,rfl⟩ := mem_image.mp hw
    exact ⟨u,(mem_product.mp h).1,v,(mem_product.mp h).2,rfl⟩
end Rigidity
