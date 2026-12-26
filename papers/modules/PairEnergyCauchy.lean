import PairEnergyStarts
import PairEnergyStatement
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! Cauchy on the fibres of an arbitrary map. In the application we
keep the multiplicities of h on the actual solution set. -/
namespace PairEnergy
open Finset
open scoped Classical
noncomputable section
variable {q Q Z H l f d x y : ℕ} {A L : Finset ℕ} {t : ZMod q} {h : ℕ → ℕ}

lemma square_sum {α : Type*} (S : Finset α) (r : α → ℕ) :
    (∑ i ∈ S, r i)^2 ≤ S.card * ∑ i ∈ S, (r i)^2 := by
  simpa using sum_mul_sq_le_sq_mul_sq S (fun _ => 1) r

lemma fourth_sum {α : Type*} (S : Finset α) (r : α → ℕ) :
    (∑ i ∈ S, r i)^4 ≤ S.card^3 * ∑ i ∈ S, (r i)^4 := by
  calc
    _ = ((∑ i ∈ S, r i)^2)^2 := by ring
    _ ≤ (S.card * ∑ i ∈ S, (r i)^2)^2 := Nat.pow_le_pow_left (square_sum S r) _
    _ ≤ S.card^2 * (S.card * ∑ i ∈ S, ((r i)^2)^2) := by
      rw [mul_pow]
      exact Nat.mul_le_mul_left _ (square_sum S (fun i => (r i)^2))
    _ = _ := by simp_rw [← pow_mul]; ring

lemma collisions {α : Type*} {S : Finset α} {T : Finset ℕ}
    {u : α → ℕ} (sub : ∀ i ∈ S, u i ∈ T) :
    S.card^2 ≤ T.card * ((S ×ˢ S).filter fun z => u z.1 = u z.2).card := by
  let B := (S ×ˢ S).filter fun z => u z.1 = u z.2
  have maps : Set.MapsTo (fun z : α × α => u z.1) ↑B ↑T :=
    fun z hz => sub _ (mem_product.mp (mem_filter.mp hz).1).1
  have fibre (j : ℕ) :
      (B.filter fun z => u z.1 = j) =
      (S.filter fun i => u i = j) ×ˢ (S.filter fun i => u i = j) := by
    ext z
    simp only [B,mem_filter,mem_product]
    constructor
    · rintro ⟨⟨⟨h₁,h₂⟩,e⟩,k⟩
      exact ⟨⟨h₁,k⟩,h₂,e.symm.trans k⟩
    · rintro ⟨⟨h₁,a⟩,h₂,b⟩
      exact ⟨⟨⟨h₁,h₂⟩,a.trans b.symm⟩,a⟩
  have count := card_eq_sum_card_fiberwise maps
  simp_rw [fibre,card_product,← sq] at count
  rw [show ((S ×ˢ S).filter fun z => u z.1 = u z.2).card = B.card from rfl,count,
    card_eq_sum_card_fiberwise sub]
  exact square_sum T _

def balanced (h : ℕ → ℕ) (n : Quad) :=
  h n.1.1 + h n.1.2 = h n.2.1 + h n.2.2

lemma pair_count (ok : ∀ x ∈ A, h x ∈ Icc 1 H) :
    A.card^4 ≤ 2*H * ((quads A).filter (balanced h)).card := by
  let u := fun z : ℕ × ℕ => h z.1 + h z.2
  have sub : ∀ z ∈ A ×ˢ A, u z ∈ Icc 1 (2*H) := by
    intro z hz
    obtain ⟨a,b⟩ := mem_product.mp hz
    have d := mem_Icc.mp (ok _ a)
    have e := mem_Icc.mp (ok _ b)
    unfold u
    exact mem_Icc.mpr (by omega)
  have bound := collisions sub
  rw [card_product,Nat.card_Icc,Nat.add_sub_cancel,
    show (A.card*A.card)^2=A.card^4 by ring] at bound
  have e : (quads A).filter (balanced h) =
      ((A ×ˢ A) ×ˢ (A ×ˢ A)).filter fun z => u z.1 = u z.2 := by
    ext z
    simp only [mem_filter,balanced,u,quads]
  rw [e]
  exact bound

def part (q l f : ℕ) (A : Finset ℕ) := A.filter fun x => tag q l x = f

lemma partition (pr : 1 < l) (co : q.Coprime l) (nd : ∀ x ∈ A, l.Coprime x) :
    A.card^4 ≤ l^3 * ∑ f ∈ Ico 1 l, (part q l f A).card^4 := by
  have sub : ∀ x ∈ A, tag q l x ∈ Ico 1 l := fun x hx => tag_mem pr co (nd x hx)
  rw [card_eq_sum_card_fiberwise sub]
  exact (fourth_sum (Ico 1 l) (fun f => (part q l f A).card)).trans
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by simp) _))

#print axioms pair_count
#print axioms partition
end
end PairEnergy
