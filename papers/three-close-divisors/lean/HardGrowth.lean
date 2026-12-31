import HardMean
import BendChart
namespace TripleBend.Exact
open Real CapHistory TripleCount
noncomputable section
variable {n k D : ℕ} {q v : ℝ}

/-- If the mean is below q times length, the last layer accounts for
at least (2−3q)/(2−2q) of the whole count. Compare the two consecutive
lengths before applying the low-mean condition. -/
theorem lastLayer (h : mean n (k+1) < q*((n:ℝ)+1)) :
    (2-3*q)*count (n+1) k ≤ q*(count (n+1) (k+1)-count (n+1) k) := by
  have y := mul_lt_mul_of_pos_right h (countPos (n+1) (k+1))
  rw [total] at y
  have p : (1-q)*count (n+1) (k+1) ≤ count n (k+1) := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < (n:ℝ)+1)
    linarith only [y]
  apply le_of_mul_le_mul_right _ (countPos (n+1) (k+1))
  have u := mul_le_mul_of_nonneg_left p (countPos (n+1) k).le
  have j := mul_le_mul_of_nonneg_right (countStep n k).ge (countPos (n+1) (k+1)).le
  have g := mul_le_mul_of_nonneg_right p (countPos (n+1) (k+1)).le
  linarith only [u,j,g,mixed n k]

/-- A uniform alternative across all n and k. The expected size is at
least q times length or within D of the cap. -/
theorem close (pq : 0 < q) (d : q ≤ D*(2-3*q)) (h : mean n k < q*((n:ℝ)+1)) :
    (k:ℝ) ≤ mean n k + D := by
  induction k with
  | zero =>
    simp only [Nat.cast_zero,mean,countNone,sub_self,mul_zero,zero_div,zero_add]
    positivity
  | succ k ih =>
    specialize ih ((meanMono n (Nat.le_succ k)).trans_lt h)
    have t := mul_le_mul_of_nonneg_left (lastLayer h) (Nat.cast_nonneg (α:=ℝ) D)
    have j := mul_le_mul_of_nonneg_right d (countPos (n+1) k).le
    have m : count (n+1) k ≤ D*(count (n+1) (k+1)-count (n+1) k) := by
      apply le_of_mul_le_mul_left _ pq
      linarith only [t,j]
    rw [Nat.cast_succ]
    apply le_of_mul_le_mul_right _ (countPos (n+1) (k+1))
    rw [add_mul (mean _ _),update]
    linarith only [m,mul_le_mul_of_nonneg_right ih (countPos (n+1) k).le]

theorem thick (pq : 0 < q) (d : q ≤ D*(2-3*q)) (h : q*((n:ℝ)+1) ≤ k) :
    q*((n:ℝ)+1) ≤ mean n (k+D) := by
  by_contra! bad
  have j := close pq d bad
  push_cast at j
  linarith only [j,bad,h]

lemma hingeBound (h : RootRate v) : hinge v ≤ 16/25 := by
  have vl := (TripleEntropy.bracket h.pos h.eq).1
  have t : v⁻¹ ≤ 1000/981 := by
    rw [←one_div,div_le_iff₀ h.pos]
    linarith only [vl]
  have r := add_one_le_exp (1-v⁻¹)
  rw [sub_eq_add_neg,exp_add] at r
  unfold hinge
  linarith only [t,r,mul_le_mul_of_nonneg_right exp_one_lt_d9.le (exp_pos (-v⁻¹)).le]

def jump (k n : ℕ) := log (count (n+1) k) - log (count n k)

lemma jumpLow (root : RootRate v) (h : n < bendIndex v k) :
    v⁻¹ ≤ jump (k + 8) n := by
  have p : 0 < hinge v := by linarith [(hingeRange root.range).1]
  have u : hinge v*((n:ℝ)+1) ≤ k := by
    rw [mul_comm,← le_div_iff₀ p,← Nat.cast_succ]
    exact (show ((n+1:ℕ):ℝ) ≤ bendIndex v k by exact_mod_cast h).trans
      (Nat.floor_le (by positivity))
  have a := mul_le_mul_of_nonneg_right (thick (D:=8) p (by norm_num;linarith only [hingeBound root]) u)
    (countPos (n+1) (k+8)).le
  rw [total,hinge] at a
  rw [jump,←neg_le_neg_iff,
    neg_sub,←log_div (countPos ..).ne' (countPos ..).ne',log_le_iff_le_exp
      (div_pos (countPos ..) (countPos ..)),div_le_iff₀ (countPos ..)]
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (n:ℝ)+1)
  linarith only [a]

lemma jumpMono (k : ℕ) : Antitone (jump k) := by
  apply antitone_nat_of_succ_le
  intro n
  rw [jump,jump,←log_div (countPos ..).ne' (countPos ..).ne',
    ←log_div (countPos ..).ne' (countPos ..).ne']
  exact log_le_log (div_pos (countPos ..) (countPos ..))
    ((div_le_div_iff₀ (countPos ..) (countPos ..)).mpr (logConcave n k))

end
end TripleBend.Exact
#print axioms TripleBend.Exact.close
#print axioms TripleBend.Exact.jumpLow
#print axioms TripleBend.Exact.jumpMono
