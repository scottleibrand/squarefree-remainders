import PairSeriesStatement

/-! For sums, the right-hand residue tests m−n. For differences
we instead slide the whole sample to start at m+1. -/
namespace PairSeries
open PairBound PairBound.Correlation PairBound.Law Finset
open scoped Classical
noncomputable section

variable {m n X T p : ℕ}

private theorem hits (hi : n ≤ m) :
    n%(p^2) ∈ mask 1 {0,m} p ↔ p^2 ∣ n ∨ p^2 ∣ m-n := by
  have h : mask 1 {0,m} p = {0,m%p^2} := by simp [mask]
  rw [h,mem_insert,mem_singleton,← Nat.dvd_iff_mod_eq_zero]
  exact or_congr Iff.rfl (Nat.modEq_iff_dvd' hi)

theorem reflected (up : m ≤ T) (lo : 0 < n) (hi : n < m) :
    emit 2 (mask 1 {0,m}) (primes T) n = ∅ ↔ Squarefree n ∧ Squarefree (m-n) := by
  rw [emit,image_eq_empty,eq_empty_iff_forall_notMem]
  constructor
  · intro no
    constructor
    · apply Nat.squarefree_iff_prime_squarefree.mpr
      intro p pr d
      rw [← sq] at d
      have le := Nat.le_of_dvd lo ((dvd_pow_self _ (by decide : 2 ≠ 0)).trans d)
      exact no p (mem_filter.mpr ⟨covers up p pr (le.trans hi.le),
        (hits hi.le).mpr (.inl d)⟩)
    · apply Nat.squarefree_iff_prime_squarefree.mpr
      intro p pr d
      rw [← sq] at d
      have le := Nat.le_of_dvd (Nat.sub_pos_of_lt hi) ((dvd_pow_self _ (by decide : 2 ≠ 0)).trans d)
      exact no p (mem_filter.mpr ⟨covers up p pr (le.trans (Nat.sub_le ..)),
        (hits hi.le).mpr (.inr d)⟩)
  rintro ⟨a,b⟩ p mem
  obtain ⟨pm,d⟩ := mem_filter.mp mem
  have pr := primes_ok T p pm
  rcases (hits hi.le).mp d with l|r
  · exact Nat.squarefree_iff_prime_squarefree.mp a p pr (by rwa [← sq])
  exact Nat.squarefree_iff_prime_squarefree.mp b p pr (by rwa [← sq])

private theorem sum_shift (M : ℕ) (f : ℕ → ℝ) :
    ∑ n ∈ Icc 1 M, f n = ∑ i ∈ range M, f (i+1) := by
  rw [range_eq_Ico,sum_Ico_add',zero_add,Ico_add_one_right_eq_Icc]

theorem count_sums (up : m ≤ T) :
    total 2 (mask 1 {0,m}) (primes T) 1 (range (m-1)) blank = (sums m:ℝ) := by
  rw [Law.total,sums,← sum_boole,sum_shift]
  apply sum_congr rfl
  intro i hi
  have lt := mem_range.mp hi
  rw [Nat.add_comm 1 i]
  exact if_congr (reflected up (by omega) (by omega : i+1 < m)) rfl rfl

theorem count_differences (mx : m ≤ X) (up : X ≤ T) :
    total 2 (mask 1 {0,m}) (primes T) (m+1) (range (X-m)) blank =
      (differences X m:ℝ) := by
  rw [Law.total,differences,← sum_boole,sum_shift]
  apply sum_congr rfl
  intro i hi
  have lt := mem_range.mp hi
  have lo (a : ℕ) (mem : a ∈ ({0,m} : Finset ℕ)) : a < m+1+i := by
    simp only [mem_insert,mem_singleton] at mem
    omega
  apply if_congr _ rfl rfl
  rw [empty_record (primes_ok T) (covers up) lo (by omega)]
  simp [show m+1+i=i+1+m by omega,and_comm]

#print axioms count_sums
#print axioms count_differences
end
end PairSeries
