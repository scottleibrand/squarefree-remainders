import StefWeight
import StefDecay
import StefRotation
namespace StefPrime
open Real Finset
open scoped Classical
noncomputable section

def trunc (c : ℕ → ℕ) (n : ℕ) := fun i => if i < n then c i else 0
def suffix (c : ℕ → ℕ) (n : ℕ) := fun i => c (n+i)
def slice (n k : ℕ) : Paths :=
  ((univ : Finset (Fin n → Fin (k+1))).image (fun a i =>
    if hi : i < n then (a ⟨i,hi⟩).val else 0)).filter (fun c => count c n = k)

lemma mem_slice {n k : ℕ} {c : ℕ → ℕ} :
    c ∈ slice n k ↔ count c n = k ∧ ∀ i, n ≤ i → c i = 0 := by
  rw [slice,mem_filter]
  constructor
  · rintro ⟨h,e⟩
    obtain ⟨a,_,rfl⟩ := mem_image.mp h
    exact ⟨e,fun i hi => by simp [not_lt.mpr hi]⟩
  · rintro ⟨e,h⟩
    refine ⟨mem_image.mpr ⟨fun i => ⟨c i, Nat.lt_succ_of_le ?_⟩,mem_univ _,?_⟩,e⟩
    · rw [← e,count]
      exact single_le_sum (f:=c) (fun _ _ => Nat.zero_le _) (mem_range.mpr i.isLt)
    · funext i
      by_cases hi : i < n
      · simp [hi]
      · simp [hi,h i (not_lt.mp hi)]

lemma cut_count (c : ℕ → ℕ) (j n : ℕ) :
    count c (j+n) = count c j + count (suffix c j) n := sum_range_add _ _ _

lemma cut_weight (c : ℕ → ℕ) (j n : ℕ) :
    weight c (j+n) = weight c j * weight (suffix c j) n := prod_range_add _ _ _

lemma wnn (c : ℕ → ℕ) (n : ℕ) : 0 ≤ weight c n :=
  prod_nonneg fun i _ => StefGrid.mn StefGrid.bpos.le (c i)

lemma cut_eq (c : ℕ → ℕ) {i j : ℕ} (h : i ≤ j) :
    count (trunc c j) i = count c i ∧ weight (trunc c j) i = weight c i := by
  have e (k) (hk : k ∈ range i) : trunc c j k = c k :=
    ite_eq_left ((mem_range.mp hk).trans_le h)
  exact ⟨sum_congr rfl e,prod_congr rfl fun k hk => congrArg poisson (e k hk)⟩

lemma distinct_slice (n k : ℕ) : distinct (slice n k) n := by
  intro c hc d hd he
  funext i
  by_cases a : i < n
  · exact he i a
  · exact ((mem_slice.mp hc).2 i (not_lt.mp a)).trans ((mem_slice.mp hd).2 i (not_lt.mp a)).symm

def joinAt (j : ℕ) (c d : ℕ → ℕ) := fun i => if i < j then c i else d (i-j)

lemma join_left (j : ℕ) (c d : ℕ → ℕ) {i : ℕ} (hi : i ≤ j) :
    count (joinAt j c d) i = count c i ∧ weight (joinAt j c d) i = weight c i := by
  have e (k) (hk : k ∈ range i) : joinAt j c d k = c k :=
    ite_eq_left ((mem_range.mp hk).trans_le hi)
  exact ⟨sum_congr rfl e,prod_congr rfl fun k hk => congrArg poisson (e k hk)⟩

@[simp] lemma join_right (j : ℕ) (c d : ℕ → ℕ) :
    suffix (joinAt j c d) j = d := by
  funext i; simp [suffix,joinAt]

open StefWalk StefGrid StefOrder
def pathMass (n : ℕ) (S : Paths) := ∑ c ∈ S, weight c n

lemma retract_wt {n m : ℕ} {F G : Paths} (f : (ℕ → ℕ) → ℕ → ℕ)
    (mem : ∀ c ∈ F, f c ∈ G) (inj : Set.InjOn f F)
    (eq : ∀ c ∈ F, weight c n = weight (f c) m) :
    pathMass n F ≤ pathMass m G := by
  have sub : F.image f ⊆ G := image_subset_iff.mpr mem
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (f:=fun c => weight c m) sub
    (fun c _ _ => wnn c m))
  rw [sum_image inj]
  exact (sum_congr rfl eq).le

lemma single_weight (c : ℕ → ℕ) (n : ℕ) :
    weight c (n+1) = StefWalk.mass b0 (c 0) * weight (suffix c 1) n := by
  rw [add_comm n 1,cut_weight]
  simp [weight,poisson,rate,b0,StefWalk.mass]

lemma single_count (c : ℕ → ℕ) (n : ℕ) :
    count c (n+1) = c 0 + count (suffix c 1) n := by
  rw [add_comm n 1,cut_count];simp [count]

lemma slice_mass (n k : ℕ) : pathMass n (slice n k) = StefWalk.mass (n*b0) k := by
  induction n generalizing k with
  | zero =>
    by_cases h : k = 0
    · subst k
      have e : slice 0 0 = {fun _ => 0} := by
        ext c;simp [mem_slice,count,funext_iff]
      simp [e,pathMass,weight,StefWalk.mass]
    · have e : slice 0 k = ∅ := by ext c;simp [mem_slice,count,Ne.symm h]
      simp [e,pathMass,StefWalk.mass,zero_pow h]
  | succ n ih =>
    have bd (c) (hc : c ∈ slice (n+1) k) : c 0 ∈ range (k+1) := by
      have e := (mem_slice.mp hc).1
      rw [single_count] at e
      exact mem_range.mpr (by omega)
    rw [pathMass,← sum_fiberwise_of_maps_to (g:=fun c => c 0) bd,Nat.cast_succ,
      add_mul,one_mul,add_comm _ b0,← mass_conv]
    apply sum_congr rfl
    intro j hj
    rw [← ih,pathMass,mul_sum]
    have h := mem_range.mp hj
    refine sum_bij' (fun c _ => suffix c 1)
      (fun d _ => joinAt 1 (fun _ => j) d) ?_ ?_ ?_ ?_ ?_
    · intro c hc
      obtain ⟨e,r⟩ := mem_slice.mp (mem_filter.mp hc).1
      have u := (mem_filter.mp hc).2
      rw [single_count] at e
      exact mem_slice.mpr ⟨by omega,fun i hi => r _ (by omega)⟩
    · intro d hd
      obtain ⟨e,r⟩ := mem_slice.mp hd
      apply mem_filter.mpr
      refine ⟨mem_slice.mpr ⟨?_,?_⟩,by simp [joinAt]⟩
      · rw [single_count,join_right,e]
        simp [joinAt,Nat.add_sub_of_le (show j ≤ k by omega)]
      · intro i hi
        exact (ite_eq_right (show ¬i<1 by omega)).trans (r _ (by omega))
    · intro c hc
      funext i
      cases i with
      | zero => exact (mem_filter.mp hc).2.symm
      | succ i => simp [joinAt,suffix,add_comm]
    · exact fun d _ => join_right _ _ _
    · intro c hc
      rw [single_weight,(mem_filter.mp hc).2]

end
end StefPrime
