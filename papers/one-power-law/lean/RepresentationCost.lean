import RepresentationRows

namespace Representation
open Finset Real Filter Spread Spread.Binary ShiftGap ShiftGap.Rankin ShiftGap.Orders PairBound
open scoped Classical
noncomputable section
variable {q r m k j B D L n a b R T X : ℕ} {δ η ε C : ℝ} {S : Finset ℕ} {w : List ℕ}

/-! Average the pointwise row estimate. A full row is affordable
for each rare translate, no matter how many primes hit it. -/

def lostRows (B L m n : ℕ) := ∑ w ∈ tuples L m, hitsAbove B L (n-shift w)
def bills (B L m n : ℕ) (δ : ℝ) := ∑ w ∈ tuples L m, flag (thinRow B δ (n-shift w))

structure Window (m L n : ℕ) : Prop where
  left : (m+1)*2^L < n
  right : n ≤ 2^(2*L)

lemma inside (win : Window m L n) (hw : w ∈ tuples L m) :
    shift w < n ∧ L ≤ length (n-shift w) ∧ length (n-shift w) ≤ 2*L := by
  have bd := (size_shift hw).1
  have lo := win.left
  rw [Nat.succ_mul] at lo
  have low : shift w + 2^L < n := lt_of_le_of_lt (Nat.add_le_add_right bd _) lo
  have left : shift w < n := lt_of_le_of_lt (Nat.le_add_right ..) low
  refine ⟨left,Nat.le_log_of_pow_le (by decide) (by omega),?_⟩
  unfold length
  apply (Nat.log_mono_right (show n-shift w-1 ≤ 2^(2*L) by
    have := win.right; omega)).trans
  rw [Nat.log_pow (by decide : 1 < 2)]

lemma costs (t : Tail r B δ) (many : r ≤ m) (rp : 0 < R) (small : 1/(R:ℝ) ≤ δ)
    (dp : 0 < δ) (big : 2^(2*R) ≤ L) (win : Window m L n)
    (budget : bills B L m n δ ≤ δ*(L:ℝ)^m) :
    lostRows B L m n ≤ 10*δ*(L:ℝ)^(m+1) := by
  have total := total_weight t many (fun w h => (inside win h).1.le)
  apply le_trans (sum_le_sum (s:=tuples L m) (fun w hw =>
    row_bound t rp small dp big ((Nat.sub_le n (shift w)).trans win.right)
      (inside win hw).2.1 (inside win hw).2.2))
  rw [← sum_mul,sum_add_distrib,sum_add_distrib,sum_scale,tuples_size]
  simp only [div_eq_mul_inv,← sum_mul]
  rw [← div_eq_mul_inv]
  have cost : (∑ w ∈ tuples L m, weight B L (n-shift w)) / δ ≤ (L:ℝ)^m * δ :=
    (div_le_iff₀ dp).mpr (by rw [mul_assoc,← sq]; exact total)
  unfold bills at budget
  rw [pow_succ,← mul_assoc (10*δ)]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  linarith

lemma safe_of_rep (h : represents n w) (B : ℕ) : safe B n w := by
  intro p hp _ _ eq
  have dv := (Nat.modEq_iff_dvd' h.2.1.le).mp eq
  rw [pow_two] at dv
  exact Nat.squarefree_iff_prime_squarefree.mp h.2.2 p hp dv

lemma row_fail {i : ℕ} (odd : Odd n) (win : Window m L n)
    (hw : w ∈ tuples L m) (hi : i ∈ range L)
    (ok : safe B n ((1+i)::w)) (distinct : ((1+i)::w).Nodup)
    (noRep : ¬represents n ((1+i)::w)) : struck B (n-shift w) i := by
  have p := inside win hw
  have eo := Nat.Odd.sub_even p.1.le odd (size_shift hw).2
  have lt : 2^(1+i) < n-shift w := legal ((mem_range.mp hi).trans_le p.2.1)
  have bad : ¬Squarefree (n-shift w-2^(1+i)) := by
    intro sf
    apply noRep
    refine ⟨distinct,by rw [shift_cons]; omega,?_⟩
    rwa [shift_cons,add_comm,Nat.sub_add_eq]
  obtain ⟨q,hq,hit,dv⟩ := primeWitness eo (by omega) lt bad
  refine ⟨q,hq,lt_of_not_ge fun le => ok q hq.1 hq.2 le ?_,hit⟩
  rw [shift_cons,add_comm]
  exact (Nat.modEq_iff_dvd' (by omega)).mpr (by rwa [Nat.sub_add_eq])

end
end Representation
