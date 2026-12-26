import PlusDistinct
import BoundaryDensity

/-! Count the pairs (t,s) with t ⊆ s, where s is an affordable deeper
subtraction. Missing pairs among the successes are bounded by the
number missing among all affordable choices. -/
namespace PlusRow
open Finset BinaryLayer Spread
open scoped Classical
noncomputable section
variable {H n k j : ℕ} {T F : Finset (Finset ℕ)} {s t : Finset ℕ}

def incidence (F T : Finset (Finset ℕ)) := ∑ s ∈ F, size (T.filter (· ⊆ s))

lemma upper (h : F ⊆ layer H (k+j)) (u : T ⊆ layer H k) :
    incidence F T ≤ size T * (H-k).choose j := by
  have a (t) (ht : t ∈ T) : (∑ s ∈ F, flag (t ⊆ s)) ≤ ((H-k).choose j:ℝ) := by
    obtain ⟨sub,len⟩ := layer_mem.mp (u ht)
    rw [flag_sum,size,Nat.cast_le]
    apply (card_le_card (filter_subset_filter (· ⊇ t) h)).trans
    rw [layer,card_filter_powersetCard_subset _ _ _ sub (by omega),slots_card,len,
        Nat.add_sub_cancel_left]
  have e (s) : size (T.filter (· ⊆ s)) = ∑ t ∈ T, flag (t ⊆ s) := (flag_sum ..).symm
  unfold incidence
  simp_rw [e]
  rw [sum_comm]
  exact (sum_le_sum a).trans_eq (sum_scale ..)

lemma lost (h : F ⊆ layer H (k+j)) (u : T ⊆ viable H k n) :
    0 ≤ size T * (H-k).choose j - incidence F T ∧
    size T * (H-k).choose j - incidence F T ≤
      size (viable H k n) * (H-k).choose j - incidence F (viable H k n) := by
  refine ⟨sub_nonneg.mpr (upper h (u.trans (filter_subset ..))),?_⟩
  have b := upper (T:=viable H k n \ T) h (sdiff_subset.trans (filter_subset ..))
  have e (s) : size ((viable H k n \ T).filter (· ⊆ s)) =
      size ((viable H k n).filter (· ⊆ s))-size (T.filter (· ⊆ s)) := by
    have f : (viable H k n \ T).filter (· ⊆ s) =
        (viable H k n).filter (· ⊆ s) \ T.filter (· ⊆ s) := by
      ext t
      simp only [mem_filter,mem_sdiff]
      tauto
    rw [f,size,size,size,card_sdiff_of_subset (filter_subset_filter _ u),
      Nat.cast_sub (card_le_card (filter_subset_filter _ u))]
  have g : size (viable H k n \ T) = size (viable H k n) - size T := by
    rw [size,size,size,card_sdiff_of_subset u,Nat.cast_sub (card_le_card u)]
  unfold incidence at b ⊢
  simp_rw [e] at b
  rw [sum_sub_distrib,g] at b
  linarith only [b]

lemma inside (h : s ∈ viable H (k+j) n) (sub : t ⊆ s) (len : t.card = k) :
    t ∈ viable H k n := by
  obtain ⟨a,lt⟩ := mem_filter.mp h
  have le : value t ≤ value s := sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _)
  exact mem_filter.mpr ⟨layer_mem.mpr ⟨sub.trans (layer_mem.mp a).1,len⟩,le.trans_lt lt⟩

lemma all_incidence (H n k j : ℕ) :
    incidence (viable H (k+j) n) (viable H k n) = size (viable H (k+j) n) * (k+j).choose j := by
  unfold incidence
  refine (sum_congr rfl (g:=fun _ => ((k+j).choose j:ℝ)) ?_).trans (sum_scale ..)
  intro s hs
  have e : (viable H k n).filter (· ⊆ s) = powersetCard k s := by
    ext t
    rw [mem_filter,mem_powersetCard]
    exact ⟨fun ⟨h,i⟩ => ⟨i,(layer_mem.mp (mem_filter.mp h).1).2⟩,
      fun ⟨a,b⟩ => ⟨inside hs a b,a⟩⟩
  rw [e,size,card_powersetCard,(layer_mem.mp (mem_filter.mp hs).1).2,
    Nat.choose_symm_of_eq_add (show k+j=k+j from rfl)]

lemma wins_incidence (hs : s ∈ viable H (k+j) n) :
    size ((good H k n).filter (· ⊆ s)) = size (subs j (n-value s) s) := by
  have len := (layer_mem.mp (mem_filter.mp hs).1).2
  have lt := (mem_filter.mp hs).2
  have e (t) (u : t ⊆ s) : n-value s + value (s \ t) = n-value t := by
    have a : value (s \ t)+value t = value s := sum_sdiff u
    omega
  rw [size,size,Nat.cast_inj]
  apply card_bij (fun t _ => s \ t)
  · intro t ht
    obtain ⟨v,u⟩ := mem_filter.mp ht
    obtain ⟨m,ok⟩ := mem_filter.mp v
    have d := (layer_mem.mp (mem_filter.mp m).1).2
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨sdiff_subset,?_⟩,?_⟩
    · rw [card_sdiff_of_subset u,len,d,Nat.add_sub_cancel_left]
    rwa [e t u]
  · intro a ha b hb eq
    have t := congrArg (fun r => s \ r) eq
    simpa only [Finset.sdiff_sdiff_eq_self (mem_filter.mp ha).2,Finset.sdiff_sdiff_eq_self (mem_filter.mp hb).2] using t
  intro u hu
  obtain ⟨m,ok⟩ := mem_filter.mp hu
  obtain ⟨sub,sz⟩ := mem_powersetCard.mp m
  have l : (s \ u).card = k := by rw [card_sdiff_of_subset sub,len,sz,Nat.add_sub_cancel]
  have a := e (s \ u) sdiff_subset
  rw [Finset.sdiff_sdiff_eq_self sub] at a
  rw [a] at ok
  exact ⟨s \ u,mem_filter.mpr ⟨mem_filter.mpr ⟨inside hs sdiff_subset l,ok⟩,sdiff_subset⟩,
    Finset.sdiff_sdiff_eq_self sub⟩

#print axioms wins_incidence
end
end PlusRow
