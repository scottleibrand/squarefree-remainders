import JointFixed

/-! Relate unordered exclusions to ordered tuples that survive the
finite sieve and fail the full one. Each permutation is a separate draw. -/
namespace JointCounts
open Finset Spread Representation
open scoped Classical
noncomputable section
variable {H B k j n : ℕ} {u v : List ℕ} {s : Finset ℕ}

def loss (B n : ℕ) (w : List ℕ) :=
  w.Nodup ∧ shift w < n ∧ safe B n w ∧ ¬ Squarefree (n-shift w)

lemma loss_after (h : loss B n (u++v)) : shift u < n ∧ loss B (n-shift u) v := by
  obtain ⟨nd,lt,test,bad⟩ := h
  have eq : shift (u++v) = shift u+shift v := by simp [shift]
  rw [eq] at lt bad
  refine ⟨by omega,(List.nodup_append.mp nd).2.1,by omega,?_,by rwa [Nat.sub_sub]⟩
  intro p pr o le hit
  apply test p pr o le
  rw [eq]
  have e := hit.add_left (shift u)
  rwa [Nat.add_sub_of_le (by omega)] at e

def orders (s : Finset ℕ) := s.toList.permutations.toFinset
lemma order_mem : u ∈ orders s ↔ u.Perm s.toList := by
  simp only [orders,List.mem_permutations,List.mem_toFinset]

lemma forget (h : u ∈ orders s) : u.toFinset = s := by
  ext a
  rw [List.mem_toFinset,(order_mem.mp h).mem_iff,mem_toList]

lemma include_order (h : s ∈ BinaryLayer.omitted B H k n) (o : u ∈ orders s) :
    u ∈ (tuples H k).filter (loss B n) := by
  obtain ⟨pass,fail⟩ := mem_sdiff.mp h
  obtain ⟨viable,test⟩ := mem_filter.mp pass
  obtain ⟨layer,lt⟩ := mem_filter.mp viable
  obtain ⟨sub,len⟩ := BinaryLayer.layer_mem.mp layer
  have nd := (order_mem.mp o).nodup_iff.mpr (nodup_toList _)
  have eq : shift u = BinaryLayer.value s := by
    rw [BinaryLayer.value,← forget o,List.sum_toFinset _ nd]
    rfl
  refine mem_filter.mpr ⟨mem_tuples.mpr ⟨?_,?_⟩,nd,by rwa [eq],?_,?_⟩
  · rw [(order_mem.mp o).length_eq,length_toList,len]
  · intro i hi
    exact BinaryLayer.slots_mem.mp (sub (mem_toList.mp ((order_mem.mp o).mem_iff.mp hi)))
  · unfold safe
    rw [eq]
    exact test
  intro sq
  rw [eq] at sq
  exact fail (mem_filter.mpr ⟨viable,sq⟩)

lemma many_orders (B H k n : ℕ) :
    (k.factorial:ℝ)*(BinaryLayer.omitted B H k n).card ≤ total H k (loss B n) := by
  let F := BinaryLayer.omitted B H k n
  have sub : F.biUnion orders ⊆ (tuples H k).filter (loss B n) := by
    intro u hu
    obtain ⟨_,m,o⟩ := mem_biUnion.mp hu
    exact include_order m o
  have dis : (↑F : Set (Finset ℕ)).PairwiseDisjoint orders := by
    intro a _ b _ ne
    exact disjoint_left.mpr fun _ x y => ne ((forget x).symm.trans (forget y))
  have ct : (F.biUnion orders).card = k.factorial * F.card := by
    rw [card_biUnion dis]
    calc
      _ = ∑ _ ∈ F, k.factorial := by
        apply sum_congr rfl
        intro s hs
        have len := (BinaryLayer.layer_mem.mp
          (mem_filter.mp (mem_filter.mp (mem_sdiff.mp hs).1).1).1).2
        rw [orders,List.toFinset_card_of_nodup (List.nodup_permutations _ (nodup_toList _)),
          List.length_permutations,length_toList,len]
      _ = _ := by rw [sum_const,smul_eq_mul,mul_comm]
  rw [total,flag_sum,size,← Nat.cast_mul,Nat.cast_le]
  exact ct.ge.trans (card_le_card sub)

#print axioms many_orders
end
end JointCounts
