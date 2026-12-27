import DefectRadical

namespace Defect
open Finset Real Filter
open scoped Classical
noncomputable section

variable {n : ℕ} {B δ : ℝ} {v : HeightInput}

theorem splits (v : HeightInput) (dp : 0 < δ) :
    ∃ D : ℕ, ∀ (n : ℕ) (T : Finset ℕ), 1 < n →
      (∀ a ∈ T, 0 < a ∧ a < n ∧ Nat.Coprime a n ∧
        radicalLog a + radicalLog (n-a) ≤ (1-δ)*log n) → T.card ≤ D := by
  obtain ⟨D,test⟩ := uniform (B:=1) v dp
  refine ⟨D,?_⟩
  intro n T np h
  have p := log_pos (Nat.one_lt_cast.mpr np : (1:ℝ) < n)
  have lo (a) (ha : a ∈ T) := (h a ha).2.1
  refine test (log n) n.primeFactors T id (fun a => n-a) p
    (by rw [one_mul];exact rad_le (by omega)) ?_
    (point_inj (a:=id) lo (Set.injOn_id _))
    (fun i hi => (height_eq (lo i hi)).ge) ?_
  · intro a ha
    exact ⟨(h a ha).1,Nat.sub_pos_of_lt (lo a ha),
      (Nat.coprime_sub_self_right (lo a ha).le).mpr (h a ha).2.2.1⟩
  intro a ha
  rw [id_eq,height_eq (lo a ha)]
  have u : (a+(n-a)).primeFactors ⊆ n.primeFactors := by rw [Nat.add_sub_of_le (lo a ha).le]
  exact (weight_le (support_sub u)).trans ((weight_union ..).trans (h a ha).2.2.2)

theorem rem_budget (v : HeightInput) (B : ℝ) (dp : 0 < δ) :
    ∃ D : ℕ, ∀ (n : ℕ) (S T : Finset ℕ) (a : ℕ → ℕ), 1 < n →
      weight S ≤ B*log n → Set.InjOn a ↑T →
      (∀ i ∈ T, 0 < a i ∧ a i < n ∧ Nat.Coprime (a i) n ∧
        (a i).primeFactors ⊆ S ∧ radicalLog (n-a i) ≤ (1-δ)*log n) →
      T.card ≤ D := by
  obtain ⟨D,test⟩ := uniform (B:=B+1) v dp
  refine ⟨D,?_⟩
  intro n S T a np price inj h
  have p := log_pos (Nat.one_lt_cast.mpr np : (1:ℝ) < n)
  have lo (i) (hi : i ∈ T) := (h i hi).2.1
  have cost : weight (S ∪ n.primeFactors) ≤ (B+1)*log n := by
    rw [add_mul,one_mul]
    exact (weight_union ..).trans (add_le_add price (rad_le (by omega)))
  refine test (log n) _ T a (fun i => n-a i) p cost ?_ (point_inj lo inj)
    (fun i hi => (height_eq (lo i hi)).ge) ?_
  · intro i hi
    exact ⟨(h i hi).1,Nat.sub_pos_of_lt (lo i hi),
      (Nat.coprime_sub_self_right (lo i hi).le).mpr (h i hi).2.2.1⟩
  intro i hi
  rw [height_eq (lo i hi)]
  apply le_trans _ (h i hi).2.2.2.2
  apply support_rem
  · rw [Nat.add_sub_of_le (lo i hi).le]
    exact subset_union_right
  exact (h i hi).2.2.2.1.trans subset_union_left

#print axioms splits
#print axioms rem_budget
end
end Defect
