import BendWords
/-! Extending the support cap by a bounded amount.
B(n,k) counts ternary words of length n with at most k nonzero letters.
The expected support size gives the exact slope of log B. -/
namespace TripleBend.Exact
open Real Finset CapHistory
noncomputable section
variable {n k : ℕ}

def mean (n k : ℕ) : ℝ := ((n:ℝ)+1)*(count (n+1) k-count n k)/count (n+1) k

lemma total (n k : ℕ) : mean n k * count (n+1) k =
    ((n:ℝ)+1)*(count (n+1) k-count n k) := div_mul_cancel₀ _ (countPos ..).ne'

lemma next (n k : ℕ) :
    count n (k+1)-count n k = TripleEntropy.words n (k+1) := by
  rw [countHard,countHard,TripleEntropy.hard,TripleEntropy.hard,sum_range_succ,add_sub_cancel_left]

theorem update (n k : ℕ) :
    mean n (k+1)*count (n+1) (k+1) = mean n k*count (n+1) k +
      ((k:ℝ)+1)*(count (n+1) (k+1)-count (n+1) k) := by
  rw [total,total]
  have m : ((n:ℝ)+1)*n.choose k = (n+1).choose (k+1)*((k:ℝ)+1) := by
    exact_mod_cast Nat.add_one_mul_choose_eq n k
  have r := congrArg (fun x => x*(2:ℝ)^(k+1)) m
  have q : ((n:ℝ)+1)*(2*TripleEntropy.words n k) =
      ((k:ℝ)+1)*TripleEntropy.words (n+1) (k+1) := by
    unfold TripleEntropy.words
    rw [pow_succ] at r ⊢
    linarith only [r]
  linarith only [congrArg (fun x => ((n:ℝ)+1)*x) (next n k),
    congrArg (fun x => ((n:ℝ)+1)*x) (next (n+1) k),
    congrArg (fun x => ((n:ℝ)+1)*x) (pascal n k),
    congrArg (fun x => ((k:ℝ)+1)*x) (next (n+1) k),q]

theorem ceiling (n k : ℕ) : mean n k ≤ k := by
  induction k with
  | zero => simp [mean,countNone]
  | succ k ih =>
    rw [Nat.cast_succ]
    apply le_of_mul_le_mul_right _ (countPos (n+1) (k+1))
    rw [update]
    linarith only [mul_le_mul_of_nonneg_right ih (countPos (n+1) k).le,countPos (n+1) k]

theorem meanMono (n : ℕ) : Monotone (mean n) := by
  apply monotone_nat_of_le_succ
  intro k
  apply le_of_mul_le_mul_right _ (countPos (n+1) (k+1))
  rw [update]
  have u := sub_nonneg.mpr (countMono (n+1) (Nat.le_succ k))
  linarith only [mul_le_mul_of_nonneg_right (ceiling n k) u,u]

lemma mixed (n k : ℕ) :
    count (n+1) k * count n (k+1) ≤ count (n+1) (k+1)*count n k := by
  have w := meanMono n (Nat.le_succ k)
  unfold mean at w
  rw [div_le_div_iff₀ (countPos ..) (countPos ..)] at w
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (n:ℝ)+1)
  linarith only [w]

theorem logConcave (n k : ℕ) :
    count (n+2) k * count n k ≤ count (n+1) k * count (n+1) k := by
  cases k with
  | zero => simp [countNone]
  | succ k =>
    have u := mixed n k
    have a := congrArg (fun x => x*count n (k+1)) (countStep (n+1) k)
    have b := congrArg (fun x => x*count (n+1) (k+1)) (countStep n k)
    linarith only [u,a,b]
end
end TripleBend.Exact
#print axioms TripleBend.Exact.meanMono
#print axioms TripleBend.Exact.logConcave
