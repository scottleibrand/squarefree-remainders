import BendOffset
namespace TripleBend
open Real TripleCount TripleEntropy CapHistory
noncomputable section
variable {v T : ℝ}

theorem absDrift (h : RootRate v) {N K M : ℕ} (t : 1 ≤ T)
    (b : balanced N T K M) (hj : bendIndex v K ≤ N) :
    drift v * distance v T K ≤ |uncapped v T N K M| +
      (3*M+CapHistory.slack+1+log 3+startHeight T M) := by
  let J := bendIndex v K
  let R := (K:ℝ)*areaToJoin v - level (rates v K) 0 J
  let A := startHeight T M
  let E := (N:ℝ) - (T+log (3/2)*K)/log 3
  let D := TripleEntropy.join v*K-J
  have g : drift v * centre v = v-1/log 3 := mul_div_cancel₀ _ (positiveDrift h).ne'
  have u : drift v * (K-centre v*T) =
      v * uncapped v T N K M + v*R + v*A - E - D := by
    have p := h.pos
    rw [mul_sub,←mul_assoc,g,uncapped,Nat.cast_sub hj]
    unfold D J E R A
    rw [drift,level,level]
    have k := gp0
    field_simp;ring
  have z : |R| ≤ log 3 := by
    unfold R
    rw [abs_sub_comm]
    exact offsetMean h K
  have m := budgetError b
  change |E| ≤ _ at m
  have d : |D| ≤ 1 := by
    obtain ⟨a,w⟩ := offsetRound v h K
    rwa [abs_of_nonneg (show 0 ≤ D from a)]
  have av : 0 < v := h.pos
  have ac := startPos t M
  have r : |v*R| ≤ log 3 := by
    rw [abs_mul,abs_of_pos av]
    exact (mul_le_of_le_one_left (abs_nonneg _) h.range.2.le).trans z
  have a : |v*A| ≤ A := by
    rw [abs_of_nonneg (mul_nonneg av.le ac)]
    exact mul_le_of_le_one_left ac h.range.2.le
  let y := uncapped v T N K M
  have k : |v*y| ≤ |y| := by
    rw [abs_mul,abs_of_pos av]; exact mul_le_of_le_one_left (abs_nonneg _) h.range.2.le
  rw [distance,←abs_of_pos (positiveDrift h),←abs_mul,u]
  change |v*y + v*R + v*A - E - D| ≤ |y| + (3*M+CapHistory.slack+1+log 3+A)
  linarith only [abs_sub (v*y+v*R+v*A-E) D,abs_sub (v*y+v*R+v*A) E,
    abs_add_le (v*y+v*R) (v*A),abs_add_le (v*y) (v*R),r,a,k,d,m]

theorem slotRange (h : RootRate v) {N : ℕ} (mid : Middle T N) (a : Slot N) :
    (a.1.val:ℝ) ≤ T ∧ T ≤ 50*↑(N-bendIndex v a.1.val) ∧ (↑(N-bendIndex v a.1.val):ℝ) ≤ 2*T := by
  have k : 2*a.1.val ≤ N+1 := by have := a.1.isLt;omega
  have ke : 2*(a.1.val:ℝ) ≤ N+1 := by exact_mod_cast k
  have j := horizonEarly h.slope.lo h.slope.hi mid.large (Nat.le_of_lt_succ a.1.isLt)
  have c := (horizonUpper h.slope.lo a.1.val).trans
    (mul_le_mul_of_nonneg_right h.slope.hi (Nat.cast_nonneg _))
  change horizon (TripleEntropy.join v) _ < _ at j
  change (horizon (TripleEntropy.join v) a.1.val : ℝ) ≤ _ at c
  rw [cutExact] at j c
  have ne : (5:ℝ) ≤ N := by exact_mod_cast mid.large
  have f : T ≤ 2*N := by nlinarith [mid.left,log_three_lt_d9]
  rw [Nat.cast_sub j.le]
  exact ⟨by linarith [mid.right],by linarith,by linarith [mid.right,Nat.cast_nonneg (α:=ℝ) (bendIndex v a.1.val)]⟩
end
end TripleBend
#print axioms TripleBend.absDrift
#print axioms TripleBend.slotRange
