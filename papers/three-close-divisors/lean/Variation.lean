import Tilt
open MeasureTheory Real
namespace NoGap
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

-- A short final segment may be appended. Only full segments require contraction.
structure Chain (μ : Measure X) (N : ℕ) (P U W : ℕ → ℝ) (a η Q ε : ℝ) where
  m : ℕ → ℕ
  p : ℕ → ℕ → ℝ
  v : ℕ → ℕ → ℝ
  t : ℕ → ℕ → ℝ
  piece : ∀ i < N, Segment μ (m i) (p i) (v i) (t i) (exp a * U i) Q
  left : ∀ i < N, p i 0 = P i
  right : ∀ i < N, p i (m i) = P (i+1)
  link : ∀ i < N, W (i+1) = W i + v i (m i)
  cost : ∀ i < N, t i (m i) ≤ ε
  pos : ∀ i, 0 ≤ U i
  growth : ∀ i, i+1 < N → U (i+1) ≤ 2 * U i
  small : ∀ i, i+1 < N → P i ≤ η * U i → 2 * U (i+1) ≤ U i
  init : W 0 = 0
  inc : Monotone W

theorem telescope (P b : ℕ → ℝ) (N : ℕ) (d : ℝ)
    (drop : ∀ i < N, exp (b i - b (i+1) - d) * P i ≤ P (i+1)) :
    exp (b 0 - b N - N*d) * P 0 ≤ P N := by
  induction N with
  | zero => simp
  | succ n ih =>
    have h := mul_le_mul_of_nonneg_left (ih (fun i hi => drop i (Nat.lt_succ_of_lt hi)))
      (exp_pos (b n - b (n+1) - d)).le
    rw [← mul_assoc, ← exp_add] at h
    rw [Nat.cast_succ, show b 0 - b (n+1) - (↑n+1)*d =
      b n - b (n+1) - d + (b 0 - b n - ↑n*d) by ring]
    exact h.trans (drop n (Nat.lt_succ_self n))

theorem survive {N : ℕ} {P U W : ℕ → ℝ} {a η Q ε B V D : ℝ}
    (s : Chain μ N P U W a η Q ε)
    (hb : 0 ≤ B) (total : W N ≤ V)
    (cap : exp V * (B+ε) ≤ Q) (short : exp (exp V * ε) ≤ 2)
    (sum : N * (exp V * ε) ≤ D)
    (base : 4 * exp (a-B) ≤ η) (start : exp (a-B) * U 0 ≤ P 0) :
    exp (B - B*exp V - D) * P 0 ≤ P N := by
  let b := fun i => B * exp (W i)
  let d := exp V * ε
  have b0 : b 0 = B := by simp [b,s.init]
  have mono : Monotone b := fun i j h =>
    mul_le_mul_of_nonneg_left (exp_le_exp.mpr (s.inc h)) hb
  have bp (i) : 0 ≤ b i := hb.trans (b0 ▸ mono (Nat.zero_le i))
  have pp : 0 ≤ P 0 := (mul_nonneg (exp_pos _).le (s.pos 0)).trans start
  have localLoss (i : ℕ) (hi : i < N) (h : exp (-(b i-a)) * U i ≤ P i) :
      exp (b i - b (i+1) - d) * P i ≤ P (i+1) := by
    have r := s.piece i hi
    have h0 : exp a * U i * exp (-b i) ≤ s.p i 0 := by
      rw [s.left i hi, mul_right_comm, ← exp_add, show a + -b i = -(b i-a) by ring]
      exact h
    have l : exp (s.v i (s.m i))*b i = b (i+1) := by
      unfold b
      rw [s.link i hi, exp_add]
      ring
    have z : s.v i (s.m i) ≤ V := by
      have t := s.inc (Nat.zero_le i)
      rw [s.init] at t
      have g := (s.inc hi).trans total
      rw [s.link i hi] at g
      linarith
    have z' : exp (s.v i (s.m i))*(b i+s.t i (s.m i)) ≤ b (i+1)+d := by
      rw [mul_add,l]
      exact add_le_add le_rfl (mul_le_mul (exp_le_exp.mpr z) (s.cost i hi)
        (r.t0 ▸ r.tm (Nat.zero_le _)) (exp_pos _).le)
    have z'' : b (i+1)+d ≤ Q := by
      have t := mul_le_mul_of_nonneg_left (exp_le_exp.mpr ((s.inc hi).trans total)) hb
      unfold b d
      linarith
    have g := segmentLoss r (bp i) (mul_nonneg (exp_pos _).le (s.pos i)) h0 (z'.trans z'')
    rw [s.left i hi, s.right i hi] at g
    exact le_trans (mul_le_mul_of_nonneg_right (exp_le_exp.mpr (by linarith only [z']))
      ((mul_nonneg (exp_pos _).le (s.pos i)).trans h)) g
  have allLoss (i : ℕ) (hi : i < N) :
      exp (b i - b (i+1) - d) * P i ≤ P (i+1) := by
    apply localLoss i hi
    refine barrier P U (fun j => b j-a) (fun j => b (j+1)-b j) i
      (η := η) ?_ ?_ ?_ s.pos ?_ ?_ ?_
    · simpa [b0,neg_sub] using start
    · intro j
      refine le_trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (by norm_num)) base
      linarith [mono (Nat.zero_le j)]
    · intro j _
      linarith
    · exact fun j hj => s.growth j (lt_of_le_of_lt hj hi)
    · exact fun j hj => s.small j (lt_of_le_of_lt hj hi)
    · intro j hj r
      have w := localLoss j (hj.trans hi) r
      have t := mul_le_mul_of_nonneg_left w (exp_pos d).le
      rw [← mul_assoc, ← exp_add, show d+(b j-b (j+1)-d) = -(b (j+1)-b j) by ring] at t
      have pj := (mul_nonneg (exp_pos _).le (s.pos j)).trans r
      exact t.trans (mul_le_mul_of_nonneg_right short ((mul_nonneg (exp_pos _).le pj).trans w))
  refine le_trans (mul_le_mul_of_nonneg_right (exp_le_exp.mpr ?_) pp) (telescope P b N d allLoss)
  rw [b0]
  have f : b N ≤ B * exp V := mul_le_mul_of_nonneg_left (exp_le_exp.mpr total) hb
  unfold d
  linarith

#print axioms telescope
#print axioms survive
end NoGap
