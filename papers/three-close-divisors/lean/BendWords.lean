import BendRoot
namespace TripleBend
open TripleEntropy TripleCount Real Finset
noncomputable section

lemma pascal (n j : ℕ) : words (n+1) (j+1) = words n (j+1)+2*words n j := by
  rw [words,words,words,Nat.choose_succ_succ,Nat.cast_add,pow_succ]
  ring

theorem countHard (n k : ℕ) : CapHistory.count n k = hard n k := by
  induction n generalizing k with
  | zero =>
    rw [CapHistory.countZero,hard,sum_range_succ']
    simp [words]
  | succ n ih =>
    cases k with
    | zero => simp [CapHistory.countNone,hard,words]
    | succ k =>
      rw [CapHistory.countStep,ih,ih,hard,hard,hard,sum_range_succ' _ (k+1),
        sum_range_succ' _ (k+1)]
      simp_rw [pascal n]
      rw [sum_add_distrib,←mul_sum]
      simp only [show words (n+1) 0 = words n 0 by simp [words]]
      ring

lemma hardCap {n k : ℕ} (hk : k ≤ n) : hard n k ≤ capped n k := by
  unfold hard capped
  refine le_trans (le_of_eq ?_) (sum_le_sum_of_subset_of_nonneg
    (range_mono (Nat.succ_le_succ hk)) (fun j _ _ => by unfold term words;positivity))
  exact sum_congr rfl fun j hj => (leftTerm n k j (Nat.le_of_lt_succ (mem_range.mp hj))).symm

/-- Exact comparison with the published lower proof's integral profile.
The loss on the logarithmic scale is at most half a logarithm plus four. -/
theorem countProfile {K i : ℕ} (hk : 0 < K) (hi : 0 < i)
    (near : (i:ℝ) ≤ 8/5*K) :
    log (CapHistory.count i K) ≤ meanSum (reference K) i ∧
    meanSum (reference K) i ≤ log (CapHistory.count i K) + (log i/2+4) := by
  rw [height hk i]
  have p : 0 < (i:ℝ) := by positivity
  split
  next e =>
    refine ⟨CapHistory.logCountLe _ _,?_⟩
    have u : 2*i ≤ 3*K := by exact_mod_cast (show 2*(i:ℝ) ≤ 3*K by linarith)
    have q := log_le_log (by positivity) (CapHistory.third i K (by omega))
    rw [log_pow,log_mul (by norm_num) (CapHistory.countPos ..).ne'] at q
    have f := log_nonneg (by exact_mod_cast hi : 1 ≤ (i:ℝ))
    linarith [log_three_lt_d9]
  next e =>
    have kn : K < i := by exact_mod_cast (show (K:ℝ) < i by linarith)
    have m : (K:ℝ) = i*((K:ℝ)/i) := by field_simp
    have a := curvedBound i K ((le_div_iff₀ p).mpr (by linarith) : 4/7 ≤ (K:ℝ)/i)
      ((div_le_iff₀ p).mpr (by linarith)) m
    have b := (log_le_iff_le_exp (CapHistory.countPos i K)).mpr
      ((countHard i K).le.trans ((hardCap kn.le).trans a))
    have h := hardWall hk kn m
    rw [←countHard] at h
    exact ⟨b,by linarith⟩

end
end TripleBend
#print axioms TripleBend.countProfile
