import PairEnergyCauchy

/-! Tuples with at most two distinct coordinates cost at most
16 times the square of the actual part size. This permits a
uniform bound even when a part is sparse. -/
namespace PairEnergy
open Finset
open scoped Classical
noncomputable section
variable {q Q Z H l f d x y : ℕ} {A L : Finset ℕ} {t : ZMod q} {h : ℕ → ℕ}

lemma mem_quads {n : Quad} : n ∈ quads A ↔ entries n ⊆ A := by
  simp only [quads,mem_product,entries,insert_subset_iff,singleton_subset_iff,and_assoc]

lemma card_quads (A : Finset ℕ) : (quads A).card = A.card^4 := by
  simp only [quads,card_product]
  ring

lemma two_entries {n : Quad} (sub : n ∈ quads A) (bad : ¬ good n) :
    ∃ z ∈ A ×ˢ A, n ∈ quads {z.1,z.2} := by
  have pos : 0 < (entries n).card := card_pos.mpr ⟨n.1.1,by simp [entries]⟩
  rw [mem_quads] at sub
  unfold good at bad
  rcases show (entries n).card = 1 ∨ (entries n).card = 2 by omega with one|two
  · obtain ⟨a,e⟩ := card_eq_one.mp one
    rw [e] at sub
    refine ⟨(a,a),mem_product.mpr ⟨sub (by simp),sub (by simp)⟩,mem_quads.mpr ?_⟩
    simp [e]
  obtain ⟨a,b,_,e⟩ := card_eq_two.mp two
  rw [e] at sub
  refine ⟨(a,b),mem_product.mpr ⟨sub (by simp),sub (by simp)⟩,mem_quads.mpr ?_⟩
  simp [e]

lemma two_bound (A : Finset ℕ) :
    ((quads A).filter fun n => ¬ good n).card ≤ 16*A.card^2 := by
  calc
    _ ≤ ((A ×ˢ A).biUnion fun z => quads {z.1,z.2}).card := by
      refine card_le_card ?_
      intro n hn
      exact mem_biUnion.mpr (two_entries (mem_filter.mp hn).1 (mem_filter.mp hn).2)
    _ ≤ ∑ z ∈ A ×ˢ A, (quads {z.1,z.2}).card := card_biUnion_le
    _ ≤ ∑ _ ∈ A ×ˢ A, 2^4 := by
      refine sum_le_sum fun z _ => ?_
      rw [card_quads]
      exact Nat.pow_le_pow_left card_le_two _
    _ = _ := by rw [sum_const,smul_eq_mul,card_product]; ring

def relevant (h : ℕ → ℕ) (A : Finset ℕ) :=
  ((quads A).filter (balanced h)).filter good

lemma absorb {r G : ℕ} (bound : r^4 ≤ 2*H*(G + 16*r^2)) :
    r^4 ≤ 1024*H^2 + 4*H*G := by
  linarith only [bound,two_mul_le_add_sq (32*H) (r^2)]

lemma local_bound (ok : ∀ x ∈ A, h x ∈ Icc 1 H) :
    A.card^4 ≤ 1024*H^2 + 4*H*(relevant h A).card := by
  apply absorb
  refine (pair_count ok).trans (Nat.mul_le_mul_left _ ?_)
  rw [← card_filter_add_card_filter_not (s:=(quads A).filter (balanced h)) good]
  refine Nat.add_le_add_left ((card_le_card ?_).trans (two_bound A)) _
  intro n hn
  obtain ⟨a,b⟩ := mem_filter.mp hn
  exact mem_filter.mpr ⟨(mem_filter.mp a).1,b⟩

#print axioms local_bound
end
end PairEnergy
