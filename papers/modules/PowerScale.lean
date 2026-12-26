import PowerCount
import RepresentationScale

/-! Adjust the denominator back to the length at the original input.
Even at a power of two the loss is at most two bits. -/
namespace PowerCounts
open AllMultipleQuestion Representation Finset
open scoped Classical
noncomputable section
variable {n k d m : ℕ} {η : ℝ}

def frequency (k n : ℕ) : ℝ :=
  let d := dimension k n
  (d.factorial:ℝ) * count k n / (Nat.log 2 n:ℝ)^d

lemma lengths (hn : 0 < n) :
    core n ≤ n ∧ Nat.log 2 (core n) ≤ Nat.log 2 n ∧
    Nat.log 2 n ≤ Nat.log 2 (core n)+2 := by
  obtain ⟨odd,split⟩ := cases_core hn
  have mp : 0 < core n := by rw [Nat.odd_iff] at odd;omega
  have le : core n ≤ n := by omega
  have up := Nat.log_mono_right (b:=2) (show n ≤ core n * 2 * 2 by omega)
  rw [Nat.log_mul_base (by decide) (by omega),Nat.log_mul_base (by decide) (by omega)] at up
  exact ⟨le,Nat.log_mono_right le,up⟩

lemma numerator (hk : 0 < k) (hn : 0 < n) :
    frequency k n =
    (((tuples (Nat.log 2 (core n)) (dimension k n)).filter (represents (core n))).card:ℝ) /
      (Nat.log 2 n:ℝ)^(dimension k n) := by
  simp only [frequency,ordered_card,Nat.cast_mul,exact_count hk hn]

lemma denominator {A H U : ℝ} (hp : 0 < H) (low : 0 < U)
    (le : U ≤ H) (ap : 0 ≤ A) (au : A ≤ U) (trim : H-U ≤ η*H) :
    |A/H - A/U| ≤ η := by
  have up : A/U ≤ 1 := (div_le_one low).mpr au
  have gap := mul_le_mul_of_nonneg_right up (sub_nonneg.mpr le)
  have eq : A/U*U = A := div_mul_cancel₀ A low.ne'
  rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (div_le_div_of_nonneg_left ap low le)),
    sub_le_iff_le_add',← sub_le_iff_le_add,le_div_iff₀ hp]
  linarith

/-- Uniform explicit cutoff for both possible dimensions. -/
theorem scale (hk : 0 < k) (hn : 0 < n) (size : 2 < Nat.log 2 n)
    (cap : 2*(k:ℝ) ≤ η*Nat.log 2 n) :
    |frequency k n - actual (dimension k n) (core n)| ≤ η := by
  obtain ⟨_,le,up⟩ := lengths hn
  have m : 0 < Nat.log 2 (core n) := by omega
  have p : 0 < Nat.log 2 n := by omega
  have dk : dimension k n ≤ k := by unfold dimension;split <;> omega
  have f : (Nat.log 2 n:ℝ) ≤ (Nat.log 2 (core n):ℝ)+2 := by exact_mod_cast up
  have c : (dimension k n:ℝ)*((Nat.log 2 n:ℝ)-Nat.log 2 (core n)) ≤ η*Nat.log 2 n :=
    calc
      _ ≤ (dimension k n:ℝ)*2 := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ ≤ (k:ℝ)*2 := by gcongr
      _ ≤ _ := by linarith
  rw [numerator hk hn,actual]
  refine denominator (by positivity) (by positivity) (by gcongr) (by positivity) ?_
    (cutoff_cost p c)
  rw [← Nat.cast_pow,← tuples_card]
  exact_mod_cast card_filter_le _ _

lemma threshold (k : ℕ) (pos : 0 < η) : ∃ N : ℕ, ∀ n ≥ N, 2 < Nat.log 2 n ∧
    2*(k:ℝ) ≤ η*Nat.log 2 n := by
  obtain ⟨j,f⟩ := exists_nat_gt (2*(k:ℝ)/η)
  refine ⟨2^(j+3),fun n ln => ?_⟩
  have h := Nat.le_log_of_pow_le (by decide) ln
  refine ⟨by omega,?_⟩
  rw [mul_comm η,← div_le_iff₀ pos]
  exact f.le.trans (by exact_mod_cast (show j ≤ Nat.log 2 n by omega))

#print axioms scale
end
end PowerCounts
