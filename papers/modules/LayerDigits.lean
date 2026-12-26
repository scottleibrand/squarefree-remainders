import SwapBinary

/-! The occupied low digits determine a small integer. Fixing higher
digits leaves a complete layer on the lower positions. -/
namespace BinaryLayer
open Finset
noncomputable section
variable {H k L m n : ℕ} {s t u : Finset ℕ}

lemma small_value (sub : s ⊆ slots L) : value s < 2^(L+1) := by
  have inc : s ⊆ range (L+1) := fun _ h =>
    mem_range.mpr (Nat.lt_succ_of_le (slots_mem.mp (sub h)).2)
  have h := sum_le_sum_of_subset_of_nonneg (f:=fun e : ℕ => (2:ℕ)^e) inc
    (fun _ _ _ => Nat.zero_le _)
  rw [Nat.geomSum_eq (by decide),show 2-1=1 by decide,Nat.div_one] at h
  have : 0 < (2:ℕ)^(L+1) := by positivity
  unfold value
  omega

lemma lower_slots (sub : s ⊆ slots (L+1)) (out : L+1 ∉ s) : s ⊆ slots L := by
  intro i hi
  have ne : i ≠ L+1 := fun e => out (e ▸ hi)
  obtain ⟨p,h⟩ := slots_mem.mp (sub hi)
  exact slots_mem.mpr ⟨p,by omega⟩

lemma top_bit (sub : s ⊆ slots (L+1)) : L+1 ∈ s ↔ 2^(L+1) ≤ value s :=
  ⟨fun h => single_le_sum (f:=fun e : ℕ => (2:ℕ)^e) (fun _ _ => Nat.zero_le _) h,
    fun e => by_contradiction fun h => (small_value (lower_slots sub h)).not_ge e⟩

lemma bits_inj (a : s ⊆ slots L) (b : t ⊆ slots L) (eq : value s = value t) : s = t := by
  induction L generalizing s t with
  | zero =>
    have sa : s = ∅ := by simpa [slots] using a
    have tb : t = ∅ := by simpa [slots] using b
    exact sa.trans tb.symm
  | succ L ih =>
    have iff : L+1 ∈ s ↔ L+1 ∈ t := by rw [top_bit a,top_bit b,eq]
    by_cases hs : L+1 ∈ s
    · have ht := iff.mp hs
      have r := lower_slots ((erase_subset (L+1) s).trans a) (by simp)
      have u := lower_slots ((erase_subset (L+1) t).trans b) (by simp)
      have e : value (s.erase (L+1)) = value (t.erase (L+1)) := by
        exact Nat.add_left_cancel ((add_sum_erase s (fun e => (2:ℕ)^e) hs).trans
          (eq.trans (add_sum_erase t (fun e => (2:ℕ)^e) ht).symm))
      exact (insert_erase hs).symm.trans ((congrArg (insert (L+1)) (ih r u e)).trans (insert_erase ht))
    exact ih (lower_slots a hs) (lower_slots b (mt iff.mpr hs)) eq

def upper (L : ℕ) (s : Finset ℕ) := s \ slots L
def bottom (L : ℕ) (s : Finset ℕ) := slots L ∩ s
lemma split (L : ℕ) (s : Finset ℕ) : upper L s ∪ bottom L s = s := by
  rw [upper,bottom,inter_comm,sdiff_union_inter]

lemma apart (L : ℕ) (s : Finset ℕ) : Disjoint (upper L s) (slots L) :=
  disjoint_left.mpr fun _ h => (mem_sdiff.mp h).2

lemma separated (L : ℕ) (s : Finset ℕ) : Disjoint (upper L s) (bottom L s) :=
  (apart L s).mono_right inter_subset_left

lemma digits (L : ℕ) (s : Finset ℕ) :
    value (upper L s) + value (bottom L s) = value s := by
  unfold value
  rw [← sum_union (separated ..),split]

lemma unique_low (big : 2^(L+1) ≤ m) (same : upper L s = upper L t)
    (x : value s ≡ n [MOD m]) (y : value t ≡ n [MOD m]) : s = t := by
  have eq := x.trans y.symm
  rw [← digits L s,← digits L t,same] at eq
  have low (v) : bottom L v ⊆ slots L := inter_subset_left
  have z := (Nat.ModEq.add_left_cancel' _ eq).eq_of_lt_of_lt
    ((small_value (low s)).trans_le big) ((small_value (low t)).trans_le big)
  exact (split L s).symm.trans (by rw [same,bits_inj (low s) (low t) z,split])

def bucket (L : ℕ) (u : Finset ℕ) (F : SwapCounts.Family) :=
  F.filter fun s => upper L s = u

lemma choices (lt : L ≤ H) (mem : s ∈ layer H k) :
    L.choose (bottom L s).card ≤ (bucket L (upper L s) (layer H k)).card := by
  rw [← layer_card]
  let f := fun t => upper L s ∪ t
  have recover (t) (h : t ∈ layer L (bottom L s).card) : bottom L (f t) = t := by
    have sub := (layer_mem.mp h).1
    ext i
    simp only [bottom,mem_inter,f,mem_union,upper,mem_sdiff]
    have : i ∈ t → i ∈ slots L := fun hi => sub hi
    tauto
  apply card_le_card_of_injOn f _ (fun x hx y hy e =>
    (recover _ hx).symm.trans ((congrArg (bottom L) e).trans (recover _ hy)))
  intro t ht
  obtain ⟨sub,len⟩ := layer_mem.mp ht
  obtain ⟨sh,sk⟩ := layer_mem.mp mem
  have dis := (apart L s).mono_right sub
  have c := card_union_of_disjoint (separated L s)
  rw [split,sk] at c
  refine mem_filter.mpr ⟨layer_mem.mpr ⟨union_subset (sdiff_subset.trans sh) (sub.trans
    (slots_mono lt)),?_⟩,?_⟩
  · rw [show f t = upper L s ∪ t from rfl,card_union_of_disjoint dis,len,c]
  change (upper L s ∪ t) \ slots L = upper L s
  rw [union_sdiff_distrib,sdiff_eq_self_of_disjoint (apart ..),sdiff_eq_empty_iff_subset.mpr sub,
    union_empty]

#print axioms choices
#print axioms unique_low
end
end BinaryLayer
