import BudgetStatement
import RosterConclusion
import SlopeTogether

/-! Match actual subtractions to their active odd prime-square rows.
An erroneous survivor must have lost at least one of its labels. -/
namespace Budget
open Finset Filter Real BinaryLayer PowerStatement JointStatement ExceptionQuestion BudgetStatement
open ShiftGap.Envelope (Good)
open RosterStatement (weight)
open Probe (band total)
open scoped Classical
noncomputable section
variable {r k K h n j X : ℕ} {P : Finset ℕ} {a b c γ δ η ε M : ℝ}

open TowellAllStatement (pool)
open RosterStatement (missed exceptions difficult)

def shifts (h k n : ℕ) := (viable h k n).image value

def error (γ η : ℝ) (w : ℕ → ℕ) (n : ℕ) :=
  Odd n ∧ ∀ P, Good P → weight P ≤ ((2:ℝ)^(H n))^γ →
    fraction (w (H n)) n + η < legalScore P (w (H n)) n

lemma injective : Set.InjOn value ↑(viable h k n) := by
  intro s hs t ht
  exact bits_inj (layer_mem.mp (mem_filter.mp hs).1).1 (layer_mem.mp (mem_filter.mp ht).1).1

lemma price_count (odd : Odd n) (top : n ≤ X) (P : Finset ℕ) (k : ℕ) :
    ((viable (H n) k n).filter (safe P n)).card ≤ U k n +
      (missed (pool X) P (shifts (H n) k n) n).card := by
  let V := viable (H n) k n
  let G := good (H n) k n
  let A := V.filter (safe P n)
  have inj : (A \ G).card ≤ (missed (pool X) P (shifts (H n) k n) n).card := by
    apply card_le_card_of_injOn value
    · intro s m
      obtain ⟨z,out⟩ := mem_sdiff.mp m
      obtain ⟨v,pass⟩ := mem_filter.mp z
      have no : ¬Squarefree (n-value s) := fun y => out (mem_filter.mpr ⟨v,y⟩)
      rw [Nat.squarefree_iff_prime_squarefree] at no
      push Not at no
      obtain ⟨p,pr,dv⟩ := no
      obtain ⟨l,lt⟩ := mem_filter.mp v
      have q : p ∣ n-value s := (dvd_mul_right p p).trans dv
      have gt : 2 < p := by
        by_contra! le
        rw [le_antisymm le pr.two_le] at q
        have r := Nat.odd_iff.mp (Nat.Odd.sub_even lt.le odd
          (even_value s (layer_mem.mp l).1))
        omega
      have up : p ≤ X := (Nat.le_of_dvd (Nat.sub_pos_of_lt lt) q).trans
        ((Nat.sub_le ..).trans top)
      have eq : value s ≡ n [MOD p^2] := (Nat.modEq_iff_dvd' lt.le).mpr (by rwa [sq])
      exact mem_filter.mpr ⟨mem_image_of_mem _ v, p, TowellComparison.pool_mem.mpr ⟨up,pr,gt⟩,
        fun mp => pass p mp eq,eq⟩
    exact (injective (h:=H n) (k:=k) (n:=n)).mono (fun _ m =>
      (mem_filter.mp (mem_sdiff.mp m).1).1)
  have sub : A ⊆ G ∪ (A \ G) := by
    intro s m
    by_cases z : s ∈ G
    · exact mem_union_left _ z
    exact mem_union_right _ (mem_sdiff.mpr ⟨m,z⟩)
  rw [JointStatement.same,LayerStatement.wins_eq]
  exact (card_le_card sub).trans ((card_union_le ..).trans (Nat.add_le_add_left inj _))

#print axioms injective
#print axioms price_count
end
end Budget
