import ChainCount
import Mathlib.Data.Fintype.EquivFin

/-! Exponential multiplicity of same-depth products over a finite
alphabet of edge ratios. The labels may depend on the entire prefix. -/

namespace Ties
open Finset Filter
noncomputable section
variable {A M : Type} [Fintype A] [DecidableEq A] [CommMonoid M] {n : ℕ}

def multiplicity (f : Fin n → A) (a : A) : Fin (n+1) :=
  ⟨#(univ.filter (fun i => f i = a)), Nat.lt_succ_of_le
    ((card_le_univ _).trans (Fintype.card_fin _).le)⟩

lemma factor (f : Fin n → A) (r : A → M) :
    ∏ i, r (f i) = ∏ a, r a ^ (multiplicity f a).val := by
  rw [←prod_fiberwise' univ f r]
  simp only [prod_const, multiplicity]

theorem many_words (m j : ℕ) :
    ∀ᶠ n : ℕ in atTop, m*(n+1)^j < 2^n := by
  filter_upwards [enough_bits (m+1) (j+1),eventually_ge_atTop 1] with n hn hp
  have a : n+1 ≤ n*(m+1)+1 := by nlinarith
  have b : m ≤ n*(m+1)+1 := by nlinarith
  apply lt_of_le_of_lt _ hn
  rw [pow_succ']
  exact Nat.mul_le_mul b (Nat.pow_le_pow_left a j)

theorem many_equal {m : ℕ} (h : m*(n+1)^Fintype.card A < 2^n)
    (labels : Choice n → Fin n → A) (r : A → M) :
    ∃ g : Fin m ↪ Choice n, ∀ i j, ∏ l, r (labels (g i) l) = ∏ l, r (labels (g j) l) := by
  let code := fun w => multiplicity (labels w)
  let fiber := fun a => univ.filter (fun w => code w = a)
  have ex : ∃ a, m ≤ #(fiber a) := by
    by_contra! no
    have e := sum_card_fiberwise_eq_card_filter univ univ code
    have u : ∑ a, #(fiber a) ≤ ∑ _a : A → Fin (n+1), m :=
      sum_le_sum (fun i _ => (no i).le)
    unfold fiber at u
    rw [e] at u
    simp only [mem_univ,filter_true,card_univ,Choice,sum_const,
      smul_eq_mul,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool] at u
    apply h.not_ge
    rwa [Nat.mul_comm]
  obtain ⟨a,ha⟩ := ex
  have hp : Fintype.card (Fin m) ≤ Fintype.card ↥(fiber a) := by simpa using ha
  obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le hp
  let f : Fin m ↪ Choice n := g.trans (Function.Embedding.subtype _)
  have eq (i : Fin m) : multiplicity (labels (f i)) = a :=
    (mem_filter.mp (g i).property).2
  refine ⟨f,fun i j => ?_⟩
  rw [factor,factor,eq i,eq j]

theorem force_collision (A : Type) [Fintype A] [DecidableEq A] :
    ∃ n, ∀ (labels : Choice n → Fin n → A) (r : A → M), ∃ x y, x ≠ y ∧
      ∏ l, r (labels x l) = ∏ l, r (labels y l) := by
  obtain ⟨n,hn⟩ := (many_words 2 (Fintype.card A)).exists
  refine ⟨n,fun labels r => ?_⟩
  obtain ⟨g,hg⟩ := many_equal hn labels r
  exact ⟨g 0,g 1,g.injective.ne (by decide),hg _ _⟩

#print axioms many_equal
#print axioms force_collision
end
end Ties
