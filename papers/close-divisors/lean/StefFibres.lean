import StefBins
namespace StefPrime
open Real Finset StefCount DivisorMean
noncomputable section
open scoped Classical
def fibre (N : ℕ) (S : Finset ℕ) := (Ioc 0 N).filter (fun n => n.primeFactors = S)
def intensity (p : ℕ) := 1 / ((p:ℝ)-1)

/-- Removing p may or may not remove it from the support. -/
lemma peel {p : ℕ} {S : Finset ℕ} (hp : Nat.Prime p) (fresh : p ∉ S) (N : ℕ) :
    p * reciprocal (fibre N (insert p S)) ≤
      reciprocal (fibre N (insert p S)) + reciprocal (fibre N S) := by
  let X := fibre N (insert p S)
  have facts (n) (hn : n ∈ X) : n/p*p=n ∧ 0<n/p ∧ n/p≤N ∧
      insert p (n/p).primeFactors = insert p S := by
    obtain ⟨a,b⟩ := mem_filter.mp hn
    obtain ⟨h1,h2⟩ := mem_Ioc.mp a
    have dvd := (Nat.mem_primeFactors.mp (show p ∈ n.primeFactors by rw [b];simp)).2.1
    have pos := Nat.div_pos (Nat.le_of_dvd h1 dvd) hp.pos
    have eq := Nat.div_mul_cancel dvd
    refine ⟨eq,pos,(Nat.div_le_self _ _).trans h2,?_⟩
    have e := Nat.primeFactors_mul pos.ne' hp.ne_zero
    rw [eq,hp.primeFactors,b,union_comm,singleton_union] at e
    exact e.symm
  have inj : Set.InjOn (fun n => n/p) ↑X := by
    intro a ha b hb h
    exact (facts a ha).1.symm.trans ((congrArg (· * p) h).trans (facts b hb).1)
  have sub : X.image (· / p) ⊆ X ∪ fibre N S := by
    intro q hq
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hq
    obtain ⟨_,a,b,e⟩ := facts n hn
    by_cases h : p ∈ (n/p).primeFactors
    · rw [insert_eq_of_mem h] at e
      exact mem_union_left _ (mem_filter.mpr ⟨mem_Ioc.mpr ⟨a,b⟩,e⟩)
    have eq := congrArg (fun T : Finset ℕ => T.erase p) e
    simp only [erase_insert h,erase_insert fresh] at eq
    exact mem_union_right _ (mem_filter.mpr ⟨mem_Ioc.mpr ⟨a,b⟩,eq⟩)
  calc
    _ = reciprocal (X.image (· / p)) := by
      rw [reciprocal,reciprocal,sum_image inj,mul_sum]
      apply sum_congr rfl
      intro n hn
      have a := (facts n hn).2.1
      have b := hp.pos
      have he := congrArg (fun x : ℕ => (x:ℝ)) (facts n hn).1
      rw [Nat.cast_mul] at he
      rw [← he]
      field_simp
    _ ≤ reciprocal (X ∪ fibre N S) :=
      sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => by positivity
    _ ≤ _ := by
      change reciprocal (X ∪ fibre N S) ≤ reciprocal X + _
      unfold reciprocal
      rw [← sum_union_inter]
      exact le_add_of_nonneg_right (sum_nonneg fun _ _ => by positivity)

theorem euler (N : ℕ) (S : Finset ℕ) (pr : ∀ p ∈ S, Nat.Prime p) :
    reciprocal (fibre N S) ≤ ∏ p ∈ S, intensity p := by
  induction S using Finset.induction_on with
  | empty =>
    have sub : fibre N ∅ ⊆ {1} := by
      intro n hn
      obtain ⟨a,b⟩ := mem_filter.mp hn
      exact mem_singleton.mpr ((Nat.primeFactors_eq_empty.mp b).resolve_left (mem_Ioc.mp a).1.ne')
    rw [prod_empty]
    exact (sum_le_sum_of_subset_of_nonneg (f := fun n : ℕ => 1 / (n:ℝ)) sub
      (fun _ _ _ => by positivity)).trans (by simp)
  | @insert p S hp ih =>
    have pp := pr p (mem_insert_self _ _)
    have u := ih (fun q h => pr q (mem_insert_of_mem h))
    have pos : 0 < (p:ℝ)-1 := sub_pos.mpr (by exact_mod_cast pp.one_lt)
    rw [prod_insert hp,intensity,one_div,le_inv_mul_iff₀ pos]
    linarith [peel pp hp N]

def admissible (A : ℝ) (N : ℕ) :=
  (ps N).powerset.filter fun S => Separated A S (fun p => log (p:ℝ))

lemma support {A : ℝ} (ha : 1 < A) (N : ℕ) :
    reciprocal (exceptions A N) ≤ ∑ S ∈ admissible A N, ∏ p ∈ S, intensity p := by
  have h : ∀ n ∈ exceptions A N, n.primeFactors ∈ admissible A N := by
    intro n hn
    obtain ⟨⟨_,hN⟩,h⟩ := mem.mp hn
    apply mem_filter.mpr
    constructor
    · apply mem_powerset.mpr
      intro p hp
      obtain ⟨a,b,c⟩ := Nat.mem_primeFactors.mp hp
      exact (memps (Nat.cast_nonneg _)).mpr ⟨a,by exact_mod_cast (Nat.le_of_dvd (Nat.pos_of_ne_zero c) b).trans hN⟩
    · exact (productSparse _ (fun p hp => (Nat.mem_primeFactors.mp hp).1)
        (by linarith : 0 < A)).mp (hereditary h (Nat.prod_primeFactors_dvd n))
  rw [reciprocal,← sum_fiberwise_of_maps_to h]
  apply sum_le_sum
  intro S hS
  apply le_trans _ (euler N S fun p hp =>
    ((memps (Nat.cast_nonneg N)).mp (mem_powerset.mp (mem_filter.mp hS).1 hp)).1)
  apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => by positivity)
  intro n hn
  obtain ⟨a,b⟩ := mem_filter.mp hn
  exact mem_filter.mpr ⟨mem_Ioc.mpr (mem.mp a).1,b⟩
end
end StefPrime
#print axioms StefPrime.support
