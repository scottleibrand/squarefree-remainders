import TerminalCount

/-! The relative capacity of a single group is at most (j+1)/(h-1).
This tends to zero at fixed j, including at the start of a binary block.
A second count bounds the sum of all unconditioned group capacities. -/
namespace Terminal
open Finset BinaryLayer TerminalStatement Spread Real Filter Representation
open scoped Classical
noncomputable section
variable {h k j n : ℕ} {s : Finset ℕ} {δ : ℝ}

lemma atom (eq : h = k+j+2) (low : 2^h ≤ n) :
    (k+j+1:ℕ)*((k+j).choose j) ≤ (j+1)*(viable h k n).card := by
  have sub : layer (k+j+1) k ⊆ viable h k n := by
    intro s hs
    obtain ⟨inc,len⟩ := layer_mem.mp hs
    exact mem_filter.mpr ⟨layer_mem.mpr ⟨inc.trans (slots_mono (by omega)),len⟩,
      (small_value inc).trans_le (by rwa [← eq])⟩
  have c := card_le_card sub
  rw [layer_card] at c
  have a := Nat.choose_mul_succ_eq (k+j) k
  rw [Nat.choose_symm_of_eq_add (show k+j=k+j from rfl),
    show k+j+1-k=j+1 by omega,mul_comm,mul_comm _ (j+1)] at a
  exact a.le.trans (Nat.mul_le_mul_left _ c)

lemma tiny (dp : 0 < δ) (j : ℕ) :
    ∀ᶠ h : ℕ in atTop, ∀ k n : ℕ, h = k+j+2 → 2^h ≤ n →
      ((k+j).choose j:ℝ) ≤ δ*size (viable h k n) := by
  obtain ⟨L,big⟩ := exists_nat_gt (((j+1:ℕ):ℝ)/δ)
  filter_upwards [eventually_ge_atTop (L+1)] with h ge
  intro k n eq low
  have a : ((j+1:ℕ):ℝ) ≤ ((k+j+1:ℕ):ℝ)*δ := by
    rw [← div_le_iff₀ dp]
    exact big.le.trans (by exact_mod_cast show L ≤ k+j+1 by omega)
  apply le_of_mul_le_mul_left _ (show 0 < ((k+j+1:ℕ):ℝ) by positivity)
  rw [← mul_assoc _ δ]
  exact le_trans (by unfold size;exact_mod_cast atom eq low)
    (mul_le_mul_of_nonneg_right a (size_nonneg _))

lemma aggregate (eq : h = k+j+2) (n : ℕ) :
    size (ends h n)*((k+j).choose j:ℝ) ≤ size (viable h k n)*((j+2).choose j:ℝ) := by
  rw [active,show h-2=k+j by omega,← PlusRow.all_incidence h n k j]
  have up := PlusRow.upper (T:=viable h k n) (F:=viable h (k+j) n)
    (filter_subset ..) (filter_subset ..)
  rwa [show h-k=j+2 by omega] at up

lemma scale (j : ℕ) :
    ∀ᶠ h : ℕ in atTop, ∀ k : ℕ, h = k+j+2 →
      (h:ℝ)^j ≤ 2*((k+j).descFactorial j:ℝ) := by
  filter_upwards [eventually_ge_atTop (2*(j*(j+2))+1)] with h big
  intro k eq
  have c : (j:ℝ)*((h:ℝ)-k) ≤ 1/2*(h:ℝ) := by
    rw [← Nat.cast_sub (by omega : k ≤ h),show h-k=j+2 by omega]
    have a : 2*((j:ℝ)*↑(j+2:ℕ)) ≤ (h:ℝ) := by
      exact_mod_cast (show 2*(j*(j+2)) ≤ h by omega)
    linarith only [a]
  have le : k^j ≤ (k+j).descFactorial j :=
    (Nat.pow_le_pow_left (by omega) j).trans (Nat.pow_sub_le_descFactorial ..)
  have b : (k:ℝ)^j ≤ ((k+j).descFactorial j:ℝ) := by exact_mod_cast le
  linarith only [cutoff_cost (by omega) c,b]

#print axioms atom
#print axioms aggregate
end
end Terminal
