import PowerReduction
import RepresentationTuples
import Mathlib.Data.List.Permutation
import Mathlib.Data.List.Sort

/-! Count each set of exponents exactly once. Account for all orderings
by a disjoint union and transport the exact cardinality along the parity split. -/
namespace PowerCounts
open MultipleQuestion AllMultipleQuestion Representation Finset
open scoped Classical
noncomputable section
variable {k n m : ℕ} {w u : List ℕ}

def choices (k n : ℕ) := (tuples (Nat.log 2 n) k).filter (valid k n)
def count (k n : ℕ) := (choices k n).card

@[simp] theorem choice : w ∈ choices k n ↔ valid k n w := by
  refine ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨?_,h⟩⟩
  refine mem_tuples.mpr ⟨h.1,fun e he => ⟨h.2.2.1 e he,?_⟩⟩
  have small : 2^e ≤ value w := List.le_sum_of_mem (List.mem_map.mpr ⟨e,he,rfl⟩)
  exact Nat.le_log_of_pow_le (by decide) (small.trans h.2.2.2.1.le)

theorem count_twice (odd : Odd m) (k : ℕ) : count k (2*m) = count k m := by
  have eq : choices k (2*m) = (choices k m).image raiseAll := by
    ext w
    simp only [choice,twice odd,mem_image]
  unfold count
  rw [eq,card_image_of_injective _ raise_inj]

theorem count_shift (odd : Odd m) (k : ℕ) : count (k+1) (2*m+2) = count k m := by
  have eq : choices (k+1) (2*m+2) = (choices k m).image attach := by
    ext w
    simp only [choice,twice_add_two odd,mem_image]
  unfold count
  rw [eq,card_image_of_injective _ attach_inj]

theorem exact_count (hk : 0 < k) (hn : 0 < n) :
    count k n = count (dimension k n) (core n) := by
  cases k with
  | zero => omega
  | succ k =>
    obtain ⟨odd,⟨h,d⟩|⟨h,d⟩|⟨h,d⟩⟩ := cases_core hn
    · rw [dimension,ite_eq_right d]
      exact congrArg (count _) h
    · rw [dimension,ite_eq_right d]
      exact (congrArg (count _) h).trans (count_twice odd _)
    rw [dimension,ite_eq_left d,Nat.add_sub_cancel]
    exact (congrArg (count _) h).trans (count_shift odd _)

private def orders (w : List ℕ) := w.permutations.toFinset

private lemma order_mem : u ∈ orders w ↔ u.Perm w := by
  simp only [orders,List.mem_toFinset,List.mem_permutations]

private lemma displayed :
    (tuples (Nat.log 2 n) k).filter (represents n) = (choices k n).biUnion orders := by
  ext w
  rw [mem_filter,mem_biUnion]
  constructor
  · rintro ⟨hw,nd,lt,sq⟩
    obtain ⟨len,positive⟩ := mem_tuples.mp hw
    let cmp := fun a b : ℕ => decide (b ≤ a)
    let u := w.mergeSort cmp
    have p : u.Perm w := List.mergeSort_perm _ _
    have ord : u.Pairwise (fun a b => cmp a b = true) :=
      List.pairwise_mergeSort (by simp [cmp]; omega) (by simp [cmp]; omega) w
    have nd' : u.Pairwise (· ≠ ·) := p.nodup_iff.mpr nd
    have eq : value u = shift w := (p.map (fun i => 2^i)).sum_eq
    refine ⟨u,choice.mpr ⟨p.length_eq.trans len,?_,
      fun e he => (positive e (p.mem_iff.mp he)).1,by rwa [eq],by rwa [eq]⟩,
      order_mem.mpr p.symm⟩
    exact (ord.and nd').imp fun h => lt_of_le_of_ne (of_decide_eq_true h.1) (Ne.symm h.2)
  rintro ⟨u,hu,perm⟩
  have p := order_mem.mp perm
  obtain ⟨len,positive⟩ := mem_tuples.mp (mem_filter.mp hu).1
  obtain ⟨_,ord,_,lt,sq⟩ := choice.mp hu
  have eq : shift w = value u := (p.map (fun i => 2^i)).sum_eq
  exact ⟨mem_tuples.mpr ⟨p.length_eq.trans len,
    fun e he => positive e (p.mem_iff.mp he)⟩,p.nodup_iff.mpr ord.nodup,
    by rwa [eq],by rwa [eq]⟩

theorem ordered_card (k n : ℕ) :
    ((tuples (Nat.log 2 n) k).filter (represents n)).card = k.factorial * count k n := by
  rw [displayed,card_biUnion]
  · calc
      _ = ∑ _ ∈ choices k n, k.factorial := by
        refine sum_congr rfl fun w hw => ?_
        have h := choice.mp hw
        rw [orders,List.toFinset_card_of_nodup (List.nodup_permutations w h.2.1.nodup),
          List.length_permutations,h.1]
      _ = _ := by simp [count,mul_comm]
  intro u hu v hv ne
  apply disjoint_left.mpr
  intro w wu wv
  have p := (order_mem.mp wu).symm.trans (order_mem.mp wv)
  exact ne (p.eq_of_pairwise (fun _ _ _ _ a b => (lt_asymm a b).elim)
    (choice.mp hu).2.1 (choice.mp hv).2.1)

#print axioms exact_count
#print axioms ordered_card
end
end PowerCounts
