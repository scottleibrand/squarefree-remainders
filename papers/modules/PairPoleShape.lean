import PairPoleStatement
import Mathlib.Tactic.SplitIfs

/-! There are three possible reduced numerators. Two equal entries
on opposite sides cancel. A repetition on the same side contributes
a coefficient of two. All surviving poles are distinct. -/
namespace PairEnergy
open Finset Polynomial

private theorem pair_small (a b : ℕ) : ({a,b} : Finset ℕ).card < 3 := by
  have h := card_insert_le a ({b} : Finset ℕ)
  rw [card_singleton] at h
  exact Nat.lt_succ_of_le h

theorem by_shape {n : Quad} (gn : good n) (S : ℕ → Prop) (T : Polynomial ℤ → Prop)
    (all : ∀ a ∈ entries n, S a)
    (two : ∀ a b, S a → S b → a ≠ b → T (Q2 a b))
    (three : ∀ a b c, S a → S b → S c → a ≠ b → a ≠ c → b ≠ c → T (Q3 a b c))
    (four : ∀ a b c d, S a → S b → S c → S d →
      a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d → T (Q4 a b c d)) :
    T (P n) := by
  obtain ⟨⟨a,b⟩,⟨c,d⟩⟩ := n
  have ha := all a (by simp [entries])
  have hb := all b (by simp [entries])
  have hc := all c (by simp [entries])
  have hd := all d (by simp [entries])
  have many (i j : ℕ) (inc : ({a,b,c,d} : Finset ℕ) ⊆ {i,j}) : False :=
    not_lt.mpr gn ((card_le_card inc).trans_lt (pair_small i j))
  dsimp only [P]
  split
  · next ab =>
    refine three _ _ _ ha hc hd ?_ ?_ ?_
    · intro ac; apply many c d; simp [← ab, ac]
    · intro ad; apply many c d; simp [← ab, ad]
    · intro cd; apply many a d; simp [← ab, cd]
  split
  · next cd =>
    refine three _ _ _ hc ha hb ?_ ?_ (by assumption)
    · intro ca; apply many b a; simp [← cd, ca]
    · intro cb; apply many a b; simp [← cd, cb]
  split
  · next ac =>
    apply two _ _ hb hd
    intro bd; apply many c d; simp [ac, bd]
  split
  · next ad =>
    apply two _ _ hb hc
    intro bc; apply many c d; simp [ad, bc]
  split
  · next bc =>
    apply two _ _ ha hd
    intro ad; apply many c d; simp [ad, bc]
  split
  · next bd =>
    apply two _ _ ha hc
    intro ac; apply many c d; simp [ac, bd]
  exact four _ _ _ _ ha hb hc hd (by assumption) (by assumption) (by assumption)
    (by assumption) (by assumption) (by assumption)


theorem degree_P (n : Quad) : (P n).natDegree ≤ 6 := by
  have one (a : ℕ) : (pole a).natDegree ≤ 1 :=
    natDegree_sub_le_of_le (natDegree_C (a:ℤ)).le natDegree_X_le
  have pair (a b : ℕ) : (pole a*pole b).natDegree ≤ 2 :=
    natDegree_mul_le_of_le (one a) (one b)
  have trio (a b c : ℕ) : ((pole a*pole b*pole c)^2).natDegree ≤ 6 :=
    natDegree_pow_le_of_le _ (natDegree_mul_le_of_le (pair a b) (one c))
  have two (a b : ℕ) : (Q2 a b).natDegree ≤ 6 := by
    exact (natDegree_sub_le_of_le (natDegree_pow_le_of_le 2 (one b))
      (natDegree_pow_le_of_le 2 (one a))).trans (by decide)
  have three (a b c : ℕ) : (Q3 a b c).natDegree ≤ 6 := by
    have dc : (2 : ℤ[X]).natDegree ≤ 0 := (natDegree_ofNat _).le
    exact (natDegree_sub_le_of_le (natDegree_sub_le_of_le
      (natDegree_mul_le_of_le dc (natDegree_pow_le_of_le 2 (pair b c)))
      (natDegree_pow_le_of_le 2 (pair a c))) (natDegree_pow_le_of_le 2 (pair a b))).trans
      (by decide)
  have four (a b c d : ℕ) : (Q4 a b c d).natDegree ≤ 6 :=
    natDegree_sub_le_of_le (natDegree_sub_le_of_le
      (natDegree_add_le_of_le (trio b c d) (trio a c d)) (trio a b d)) (trio a b c)
  dsimp only [P]
  split_ifs
  · exact three _ _ _
  · exact three _ _ _
  · exact two _ _
  · exact two _ _
  · exact two _ _
  · exact two _ _
  · exact four _ _ _ _

#print axioms PairEnergy.degree_P
end PairEnergy
