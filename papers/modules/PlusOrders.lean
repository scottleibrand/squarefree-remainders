import PlusSparse
import JointTuples

/-! Compare independent additions with choosing a subset from a
prescribed set of positions. Only the number of unusable tuples matters. -/
namespace PlusRow
open Finset Representation Spread BinaryLayer Real
open JointCounts (orders order_mem forget)
open scoped Classical
noncomputable section
variable {H j y : ℕ} {s : Finset ℕ}

def subs (j y : ℕ) (s : Finset ℕ) :=
  (powersetCard j s).filter fun t => Squarefree (y+value t)
def perms (j : ℕ) (s : Finset ℕ) := (powersetCard j s).biUnion orders

lemma apart (j : ℕ) (s : Finset ℕ) :
    (↑(powersetCard j s) : Set (Finset ℕ)).PairwiseDisjoint orders := by
  intro a _ b _ ne
  exact disjoint_left.mpr fun _ x y => ne ((forget x).symm.trans (forget y))

lemma order_size (s : Finset ℕ) : (orders s).card = s.card.factorial := by
  rw [orders,List.toFinset_card_of_nodup (List.nodup_permutations _ (nodup_toList _)),
    List.length_permutations,length_toList]

lemma perms_size (j : ℕ) (s : Finset ℕ) : (perms j s).card = s.card.descFactorial j := by
  rw [perms,card_biUnion (apart ..),Nat.descFactorial_eq_factorial_mul_choose]
  calc
    _ = ∑ _ ∈ powersetCard j s, j.factorial :=
      sum_congr rfl fun t ht => by rw [order_size,(mem_powersetCard.mp ht).2]
    _ = _ := by rw [sum_const,smul_eq_mul,card_powersetCard,mul_comm]

lemma contained (sub : s ⊆ slots H) (j : ℕ) : perms j s ⊆ tuples H j := by
  intro u hu
  obtain ⟨t,ht,o⟩ := mem_biUnion.mp hu
  obtain ⟨inc,len⟩ := mem_powersetCard.mp ht
  have p := order_mem.mp o
  refine mem_tuples.mpr ⟨?_,fun i hi => slots_mem.mp (sub (inc
    (mem_toList.mp (p.mem_iff.mp hi))))⟩
  rw [p.length_eq,length_toList,len]

lemma sum_orders (j y : ℕ) (s : Finset ℕ) :
    (∑ u ∈ perms j s, flag (win y u)) = j.factorial*size (subs j y s) := by
  rw [perms,sum_biUnion (apart ..),subs,← flag_sum,mul_sum]
  apply sum_congr rfl
  intro t ht
  have a : (∑ u ∈ orders t, flag (win y u)) =
      ∑ _ ∈ orders t, flag (Squarefree (y+value t)) := by
    apply sum_congr rfl
    intro u hu
    have nd := (order_mem.mp hu).nodup_iff.mpr (nodup_toList _)
    have eq : shift u = value t := by
      rw [← forget hu,value,List.sum_toFinset _ nd]
      rfl
    rw [win,eq]
  rw [a,sum_const,nsmul_eq_mul,order_size,(mem_powersetCard.mp ht).2]

lemma restrict (sub : s ⊆ slots H) (j y : ℕ) :
    0 ≤ total H j (win y) - j.factorial*size (subs j y s) ∧
    total H j (win y) - j.factorial*size (subs j y s) ≤
      (H:ℝ)^j - (s.card.descFactorial j:ℝ) := by
  rw [← sum_orders,total]
  have p := contained sub j
  refine ⟨sub_nonneg.mpr (sum_le_sum_of_subset_of_nonneg p (fun _ _ _ => nn _)),?_⟩
  have c := sum_le_sum_of_subset_of_nonneg (f:=fun u => 1-flag (win y u)) p
    (fun _ _ _ => sub_nonneg.mpr (flag_le_one _))
  rw [sum_sub_distrib,sum_sub_distrib,sum_size,sum_size,tuples_size,size,perms_size] at c
  linarith only [c]

#print axioms restrict
end
end PlusRow
