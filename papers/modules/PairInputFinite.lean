import PairInputScale

/-! The last two-prime step uses PositiveAt directly. The existing
tally, reserve and approximation lemmas are unchanged. The slack
powers match the earlier finite comparison in FarFinite. -/
namespace PairInput
open Finset Real Filter WeightedGap PairBound PairBound.Correlation PairBound.Law PairBound.Law.Far
open scoped Classical
noncomputable section

variable {P H S : Finset ℕ} {k R T Y b N : ℕ} {F : Test}

lemma gather (pair : PositiveAt T Y R) (sz : ∀ n ∈ S, n ≤ R^(Y+T))
    (obs : ∀ n ∈ S, found T Y R n H) (hs : H.card ≤ R) :
    S.card ≤ R^(Y+11) := by
  let cond (n : ℕ) (p : ℕ × ℕ) := ∃ q r, q ≤ r ∧ Joint T Y R n p.1 p.2 q r
  apply (select (H ×ˢ H) cond (R^(Y+9)) _ _).trans
  · rw [card_product,← sq]
    exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hs 2)).trans_eq
      (by rw [← pow_add,show Y+9+2=Y+11 by omega])
  · intro n hn
    obtain ⟨a,ha,b,hb,h⟩ := obs n hn
    exact ⟨(a,b),mem_product.mpr ⟨ha,hb⟩,h⟩
  exact fun p _ V vs t => pair p.1 p.2 V (fun n hn => sz n (vs hn)) t

lemma overflow (s : Grid T Y R) (pr : Primes P) (cap : H.card ≤ R)
    (pair : PositiveAt T Y R) (lo : ∀ a ∈ H, a < b) (hi : b+N ≤ R^(Y+T)+1) :
    spill 2 (mask 1 H) (R^T) (R^Y) ∅ P b (range N) ≤ (R:ℝ)^(Y+21) := by
  let I := (range N).filter (fun i => found T Y R (b+i) H)
  have u (i) (hi' : i ∈ range N) : b+i ≤ R^(Y+T) := by have := mem_range.mp hi';omega
  have size : I.card ≤ R^(Y+11) := by
    have inj : Set.InjOn (fun i => b+i) ↑I := fun _ _ _ _ h => Nat.add_left_cancel h
    rw [← card_image_of_injOn inj]
    apply gather pair _ _ cap
    · intro n hn
      obtain ⟨i,m,rfl⟩ := mem_image.mp hn
      exact u i (mem_filter.mp m).1
    intro n hn
    obtain ⟨i,m,rfl⟩ := mem_image.mp hn
    exact (mem_filter.mp m).2
  unfold spill
  apply (sum_le_sum (s:=range N) (fun i h => tally_bound s pr cap
    (fun a ha => (lo a ha).trans_le (Nat.le_add_right ..)) (u i h))).trans
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  have e : (I.card:ℝ) ≤ (R:ℝ)^(Y+11) := by exact_mod_cast size
  exact (mul_le_mul_of_nonneg_right e (by positivity : 0 ≤ (R:ℝ)^10)).trans_eq (by rw [← pow_add])

theorem finite (s : Grid T (423*k) R) (pr : Primes P) (cap : H.card ≤ R)
    (pair : PositiveAt T (423*k) R) (lo : ∀ a ∈ H, a < b) (hi : b+N ≤ R^(423*k+T)+1)
    (nx : N ≤ R^(423*k+T)) (res : reserve (mask 1 H) P (slope k) ≤ R)
    (score : Bounded F 1) :
    |total 2 (mask 1 H) P b (range N) F - N*ideal 2 (mask 1 H) P F| ≤
      (R:ℝ)^(423*k+22) := by
  have rp := s.one
  have := s.gap
  have big := s.rp
  have a := approximate (funds s.gap s.tp (by have := s.gap;have := s.tp;omega : 1 ≤ k)
    rp nx) (Nat.pow_le_pow_right rp (by omega)) score (mask_valid 1 H pr) b
  apply a.trans
  apply (add_le_add (mul_le_mul_of_nonneg_left res (by positivity))
    (overflow s pr cap pair lo hi)).trans
  have g : (4:ℝ) ≤ R := by exact_mod_cast (le_trans (by decide : 4 ≤ 100) big)
  have w : 1 ≤ (R:ℝ) := by linarith
  have t := pow_le_pow_right₀ w (by omega : 423*k+1+1 ≤ 423*k+21)
  rw [pow_succ' (R:ℝ) (423*k+21),mul_assoc,← pow_succ]
  nlinarith [mul_le_mul_of_nonneg_right g (by positivity : (0:ℝ) ≤ (R:ℝ)^(423*k+21))]

#print axioms finite
end
end PairInput
