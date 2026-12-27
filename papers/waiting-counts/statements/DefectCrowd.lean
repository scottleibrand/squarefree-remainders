import DefectLocal

namespace Defect
open Finset Real Filter
open scoped Classical
noncomputable section
variable {B R n m p : ℕ} {J U S P : Finset ℕ} {Z Y σ ε : ℝ}
variable {X η κ C : ℝ} {K : ℕ}

def pool (X : ℝ) (η : ℝ) := (range (⌈X^η⌉₊ + 1)).filter fun p : ℕ => p.Prime ∧ (p:ℝ) ≤ X^η
def high (X η : ℝ) (K : ℕ) := (pool X η).filter fun p => K < p

lemma pool_iff : p ∈ pool X η ↔ p.Prime ∧ (p:ℝ) ≤ X^η := by
  rw [pool,mem_filter]
  exact and_iff_right_of_imp fun h => mem_range.mpr
    (Nat.lt_succ_of_le (Nat.cast_le.mp (h.2.trans (Nat.le_ceil _))))

lemma high_iff : p ∈ high X η K ↔ K < p ∧ p.Prime ∧ (p:ℝ) ≤ X^η := by
  rw [high,mem_filter,pool_iff,and_comm]

lemma density_cost (rp : 0 < R) (ru : (R:ℝ) ≤ X)
    (kp : 0 < κ) (base : exp (1/κ) ≤ K) (large : 2*(K:ℝ)+2 ≤ κ*log X)
    (many : κ*log X ≤ (eligible (pool X η) S n).card) :
    R ≤ (prodP (eligible (high X η K) S n))^2 := by
  let U := eligible (high X η K) S n
  have sub : eligible (pool X η) S n ⊆ U ∪ range (K+1) := by
    intro p hp
    obtain ⟨m,v⟩ := mem_filter.mp hp
    by_cases hi : K < p
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_filter.mpr ⟨m,hi⟩,v⟩)
    exact mem_union_right _ (mem_range.mpr (by omega))
  have c := many.trans (Nat.cast_le.mpr ((card_le_card sub).trans (card_union_le ..)))
  rw [card_range] at c
  push_cast at c
  have low : κ*log X ≤ 2*(U.card:ℝ) := by linarith
  have h (p) (hp : p ∈ U) := high_iff.mp (mem_filter.mp hp).1
  have pos (p) (hp : p ∈ U) : 0 < p := (h p hp).2.1.pos
  have pp : 0 < prodP U := prod_pos pos
  have b : (∑ _ ∈ U, 1/κ) ≤ ∑ p ∈ U, log p := by
    exact sum_le_sum fun p hp => (le_log_iff_exp_le
      (Nat.cast_pos.mpr (pos p hp))).mpr (base.trans (Nat.cast_le.mpr (h _ hp).1.le))
  rw [sum_const,nsmul_eq_mul,←log_prod (fun q hq => (Nat.cast_pos.mpr (pos _ hq)).ne'),
    ← Nat.cast_prod] at b
  change (U.card:ℝ)*(1/κ) ≤ log (prodP U) at b
  rw [mul_one_div,div_le_iff₀ kp] at b
  change R ≤ (prodP U)^2
  apply Nat.cast_le (α:=ℝ) |>.mp
  rw [Nat.cast_pow,←log_le_log_iff (by positivity) (by positivity), log_pow]
  push_cast
  have v : log X ≤ 2*log (prodP U) := by
    apply le_of_mul_le_mul_left _ kp
    linarith only [low,b]
  exact (log_le_log (by positivity) ru).trans v

#print axioms density_cost
end
end Defect
