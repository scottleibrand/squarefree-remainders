import BoxMark

namespace Protected
open Finset Real
noncomputable section

def bill (b : ℝ) (M : Finset Mark) := ∑ m ∈ M, price b m.1

lemma charge_le {b : ℝ} (hb : Budget b) (M : Finset Mark) (P : Finset ℕ) :
    charge (marks M) b P ≤ bill b M := by
  let R := P ∪ M.image Prod.fst
  apply (charge_mono _ hb (show P ⊆ R from subset_union_left)).trans
  have f := sum_fiberwise_of_maps_to (s := M) (t := R) (g := Prod.fst)
    (fun m hm => mem_union_right _ (mem_image_of_mem Prod.fst hm)) (fun m => price b m.1)
  rw [bill,←f]
  apply sum_le_sum
  intro i _
  have eq (m : Mark) (h : m ∈ M.filter (fun m => m.1 = i)) : price b m.1 = price b i :=
    congrArg (price b) (mem_filter.mp h).2
  rw [sum_congr rfl eq,sum_const,nsmul_eq_mul,mul_comm]
  exact le_rfl

lemma bill_le {b : ℝ} (hb : Budget b) (M : Finset Mark) :
    bill b M ≤ M.card * log 2 := by
  apply (sum_le_sum (s := M) (fun m _ => hb.cost_le m.1)).trans
  simp

def Miss {I : Type} (F : Finset I) (d a : I → ℕ) (x : ℕ) :=
  ∀ i ∈ F, ¬x ≡ a i [MOD d i]

def Finish {I : Type} (F : Finset I) (d a : I → ℕ) (G : Finset ℕ) (c : ℕ → ℕ) :=
  ∀ x, Miss F d a x → ∃ q ∈ G, x ≡ c q [MOD q]

def Explain {I : Type} (F : Finset I) (d a : I → ℕ) (x : ℕ) (M : Finset Mark) :=
  (∀ m ∈ M, Mark.safe m x) ∧ ∀ i ∈ F, ∃ m ∈ M, Mark.blocks m (d i) (a i)

/-- The initial family may use the same modulus repeatedly. -/
theorem price_floor {b : ℝ} (hb : Budget b) :
    ∃ X : ℝ, 0 < X ∧ ∀ {I : Type} (F : Finset I) (d a : I → ℕ) (G : Finset ℕ)
    (c : ℕ → ℕ) (x : ℕ) (M : Finset Mark), Explain F d a x M → Finish F d a G c →
    (∀ q ∈ G, 1 < q) → ∃ q ∈ G, log q < X + bill b M := by
  classical
  obtain ⟨X,hX,H⟩ := protected_integer hb
  refine ⟨X,hX,fun F d a G c x M e cover nz => ?_⟩
  by_contra! far
  obtain ⟨n,hn⟩ := (G ∪ F.image d).exists_nat_subset_range
  have g (q) (hq : q ∈ G) := mem_range.mp (hn (mem_union_left _ hq))
  have f (i) (hi : i ∈ F) := mem_range.mp (hn (mem_union_right _ (mem_image_of_mem d hi)))
  obtain ⟨u,hu,miss⟩ := H n (marks M) c G
    (fun p hp => marks_legal e.1 (in_past.mp hp).2) nz g
    (fun q hq => (add_le_add_right (charge_le hb M (past n)) X).trans (far q hq))
  have avoids : Miss F d a u := by
    intro i hi
    obtain ⟨m,hm,blk⟩ := e.2 i hi
    exact protect_mark hu hm blk (f i hi)
  obtain ⟨q,hq,yes⟩ := cover u avoids
  exact miss q hq yes

#print axioms price_floor
end
end Protected
