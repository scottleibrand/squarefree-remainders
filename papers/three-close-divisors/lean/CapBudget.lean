import CapExact
namespace CapHistory
open Real Finset
noncomputable section

lemma countMono (n : ℕ) {a b : ℕ} (h : a ≤ b) : count n a ≤ count n b := by
  induction n generalizing a b with
  | zero => simp [countZero]
  | succ n ih =>
    cases a with
    | zero =>
      rw [countNone]
      simpa [countZero] using countLe b (Nat.zero_le (n+1))
    | succ a =>
      cases b with
      | zero => omega
      | succ b =>
        rw [countStep,countStep]
        exact add_le_add (ih h) (mul_le_mul_of_nonneg_left (ih (by omega)) (by norm_num))

lemma growth (n k : ℕ) : count (n+1) k ≤ 3 * count n k := by
  cases k with
  | zero => norm_num [countNone]
  | succ k =>
    rw [countStep]
    linarith [countMono n (Nat.le_succ k)]

lemma growthTwo (n j k : ℕ) (h : n ≤ j+2) : count n k ≤ 9*count j k := by
  apply (countLe k h).trans
  linarith [growth j k,growth (j+1) k]

/-- Increasing the cap by one. Charge each new word for each of its
nonzero slots and erase that slot. There are at most 2n preimages. -/
theorem countChange (n k : ℕ) :
    ((k:ℝ)+1)*(count n (k+1)-count n k) ≤ 2*n*count n k := by
  induction n generalizing k with
  | zero => simp [countZero]
  | succ n ih =>
    cases k with
    | zero =>
      have a := ih 0
      rw [countStep]
      simp only [countNone,Nat.cast_zero,Nat.cast_add,Nat.cast_one] at *
      linarith
    | succ k =>
      rw [countStep,countStep n k]
      have a := ih (k+1)
      push_cast at a ⊢
      linarith only [a,ih k,countPos n k]

lemma countFive (n k : ℕ) (h : n ≤ 2*(k+1)) :
    count n (k+1) ≤ 5*count n k := by
  have z : (n:ℝ) ≤ 2*((k:ℝ)+1) := by exact_mod_cast h
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < k+1)
  linarith only [countChange n k,mul_le_mul_of_nonneg_right z (countPos n k).le]

def horizon (s : ℝ) (k : ℕ) := ⌊s*k⌋₊
lemma horizonUpper {s : ℝ} (hs : 0 ≤ s) (k : ℕ) : (horizon s k : ℝ) ≤ s*k :=
  Nat.floor_le (by positivity)

lemma horizonStep {s : ℝ} (lo : 0 ≤ s) (hs : s ≤ 8/5) (k : ℕ) :
    horizon s (k+1) ≤ horizon s k + 2 := by
  have a := Nat.lt_floor_add_one (s*k)
  apply Nat.le_of_lt_succ
  unfold horizon
  apply (Nat.floor_lt (by positivity : 0 ≤ s*↑(k+1))).mpr
  push_cast;linarith

lemma horizonSpan {s : ℝ} (lo : 0 ≤ s) (hi : s ≤ 8/5) (k : ℕ) :
    6*(horizon s k - 1) ≤ 11*k ∧ horizon s k ≤ 2*k := by
  have z := (horizonUpper lo k).trans (mul_le_mul_of_nonneg_right hi (Nat.cast_nonneg k))
  have a : 5*horizon s k ≤ 8*k := by
    have b : (5:ℝ)*horizon s k ≤ 8*k := by linarith
    exact_mod_cast b
  omega

theorem adjacent {s : ℝ} (lo : 0 ≤ s) (hi : s ≤ 8/5) (k j : ℕ)
    (h : j ≤ horizon s (k+1)) :
    log (count j (k+1)) ≤ log (count (min j (horizon s k)) k) + log 45 := by
  have a := horizonStep lo hi k
  have b := (horizonSpan lo hi (k+1)).2
  have x := countFive j k (by omega)
  have y := growthTwo j (min j (horizon s k)) k (by omega)
  rw [←log_mul (countPos ..).ne' (by norm_num)]
  apply log_le_log (countPos ..)
  linarith

/-- A rational certificate for the only logarithmic inequality needed
to stop by ceil(N/2) whenever N ≤ 1.1 T. -/
theorem countCut : log 3 - 10/11 ≤ toll/2 := by
  have z : log 6 ≤ 20/11 := by
    let x : ℝ := 41/40
    have x0 : 0 < x := by unfold x;norm_num
    have a := log_le_sub_one_of_pos (by positivity : 0 < 6/x^72)
    rw [log_div (by norm_num) (by positivity),log_pow] at a
    have b := log_le_sub_one_of_pos x0
    have r : 6/x^72 - 1 + 72*(x-1) ≤ 20/11 := by unfold x; norm_num
    rw [show ((72:ℕ):ℝ)=72 by norm_num] at a
    exact (sub_le_iff_le_add.mp a).trans ((add_le_add le_rfl
      (mul_le_mul_of_nonneg_left b (by norm_num : (0:ℝ) ≤ 72))).trans r)
  rw [show (6:ℝ) = 3*2 by norm_num,log_mul (by norm_num) (by norm_num)] at z
  rw [toll,log_div (by norm_num) (by norm_num)]
  linarith

lemma horizonEarly {s : ℝ} (lo : 0 ≤ s) (hi : s ≤ 8/5)
    {N k : ℕ} (large : 5 ≤ N) (h : k ≤ (N+1)/2) : horizon s k < N := by
  have a : 2*k ≤ N+1 := by omega
  have b : (2:ℝ)*k ≤ N+1 := by exact_mod_cast a
  have z := (horizonUpper lo k).trans (mul_le_mul_of_nonneg_right hi (Nat.cast_nonneg k))
  have f : (5:ℝ) ≤ N := by exact_mod_cast large
  have r : (horizon s k:ℝ) < N := by linarith
  exact_mod_cast r

lemma enough {N : ℕ} {T : ℝ} (h : N ≤ (11/10:ℝ)*T) :
    N*log 3-T ≤ toll*((N+1)/2:ℕ) := by
  have a : N ≤ 2*((N+1)/2) := by omega
  have b : (N:ℝ) ≤ 2*((((N+1)/2):ℕ):ℝ) := by exact_mod_cast a
  linarith only [h,mul_le_mul_of_nonneg_right countCut (Nat.cast_nonneg N),
    mul_le_mul_of_nonneg_left b tollPos.le]
end
end CapHistory
#print axioms CapHistory.adjacent
#print axioms CapHistory.countCut
#print axioms CapHistory.enough
