import SlopeBill

/-! Add the reflected intervals over the disjoint partition. -/
namespace Slope
open Finset BinaryLayer Spread EdgeLaw Terminal TerminalStatement
open scoped Classical
noncomputable section
variable {R : ℕ → Prop}
variable {h k K n q W : ℕ} {s : Finset ℕ} {a δ : ℝ}

theorem large (ap : 0 < a) (al : a ≤ 1) (dp : 0 < δ) (fit : k+2 ≤ h)
    (thin : h-k ≤ K) (big : 4*K ≤ h) (odd : Odd n) (lo : 2^h ≤ n)
    (ok : prepared R a δ h K n) :
    (a - 2*δ*(K+1)) * size (viable h k n) ≤ size (marked R h k n) := by
  let P (s : Finset ℕ) := ∃ t ∈ viable h k n, belongs h s t
  have per (s) (xs : s ∈ layer h (k+1)) :
      a * size (part h (viable h k n) s) ≤
        size (part h (marked R h k n) s) + flag (P s) * (δ*h) := by
    by_cases m : P s
    · rw [yes m,one_mul]
      exact row xs odd ap al dp (by omega) thin ok
    have z : part h (viable h k n) s = ∅ := eq_empty_iff_forall_notMem.mpr fun t ht =>
      m ⟨t,(mem_filter.mp ht).1,(mem_filter.mp ht).2⟩
    rw [no m,zero_mul,add_zero,z,show size (∅ : Finset (Finset ℕ)) = 0 by simp [size],mul_zero]
    exact size_nonneg _
  have b := sum_le_sum per
  rw [← mul_sum,partition (F:=viable h k n) (k:=k) (j:=1) (filter_subset ..) (by omega), sum_add_distrib,
    partition (F:=marked R h k n) (k:=k) (j:=1) ((filter_subset ..).trans (filter_subset ..)) (by omega),
    ← sum_mul,flag_sum] at b
  change _ ≤ size (marked R h k n) + size (live h k 1 n) * (δ*h) at b
  linarith only [b,mul_le_mul_of_nonneg_left (charge_lines big fit thin lo) dp.le]

#print axioms large
end
end Slope
