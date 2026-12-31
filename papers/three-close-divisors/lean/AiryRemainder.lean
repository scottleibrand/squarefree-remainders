import AiryZero

/-! A uniform error bound for truncation of either Airy fundamental
solution. No asymptotics or special function constants are supplied. -/
noncomputable section
open Real Finset Set
namespace AiryODE.Numeric
variable {d n m : ℕ} {x : ℝ}

def gap (d n : ℕ) := (3*n+d+2)*(3*n+d+3)

theorem gap_pos (d n : ℕ) : 0 < gap d n := by unfold gap;positivity

theorem gap_mono (d : ℕ) : Monotone (gap d) := by
  intro i j h
  exact Nat.mul_le_mul (by omega) (by omega)

theorem term_step (d n : ℕ) (x : ℝ) :
    term d (n+1) x = term d n x * (x^3/gap d n) := by
  unfold term gap
  rw [show 3*(n+1)+d=3*n+d+3 by omega,pow_add x (3*n+d),coeff,Nat.cast_mul]
  ring

theorem half_step (p : 2*|x|^3 ≤ gap d n) (a : n ≤ m) :
    ‖term d (m+1) x‖ ≤ ‖term d m x‖ * (1/2) := by
  rw [term_step,norm_mul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  have hp : 0 < (gap d m : ℝ) := Nat.cast_pos.mpr (gap_pos d m)
  rw [Real.norm_eq_abs,abs_div,abs_pow,abs_of_pos hp,div_le_iff₀ hp]
  linarith only [p,(Nat.cast_le (α := ℝ)).mpr (gap_mono d a)]

theorem remainder (p : 2*|x|^3 ≤ gap d n) :
    |sol d x - ∑ i ∈ range n, term d i x| ≤ 2*|term d n x| := by
  have a (i : ℕ) : ‖term d (i+n) x‖ ≤ (1/2)^i * ‖term d n x‖ := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [Nat.succ_add,pow_succ]
      exact (half_step p (Nat.le_add_left n i)).trans
        ((mul_le_mul_of_nonneg_right ih (by norm_num : (0:ℝ) ≤ 1/2)).trans_eq (by ring))
  have g := (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num)).mul_right ‖term d n x‖
  have v : Summable fun i => ‖term d (i+n) x‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) a g
  rw [sol,← (summableTerm d x).sum_add_tsum_nat_add n,add_sub_cancel_left,
    ← Real.norm_eq_abs,← Real.norm_eq_abs]
  exact (norm_tsum_le_tsum_norm v).trans
    ((v.tsum_le_tsum a g).trans_eq (by rw [tsum_mul_right,tsum_geometric_two]))

/-- Only three coefficients are needed for a zero-free fundamental
solution on the interval of interest. -/
theorem B_negative {t : ℝ} (p : 0 < t) (a : t^3 ≤ 13) : B.f (-t) < 0 := by
  have e : 2*|-t|^3 ≤ (gap 1 3 : ℝ) := by
    rw [abs_neg,abs_of_pos p];norm_num [gap];linarith
  have h := (abs_le.mp (remainder e)).2
  norm_num [Finset.sum_range_succ,term,coeff,abs_mul,abs_pow,abs_of_pos p] at h
  change sol 1 (-t) < 0
  have b : -1+t^3/12-t^6/504+2*t^9/45360 < 0 := by
    have z := mul_le_mul_of_nonneg_left a (show 0 ≤ t^6 by positivity)
    linarith only [z,sq_nonneg (t^3-10),a]
  linarith only [h,mul_neg_of_pos_of_neg p b]

/-- Bracket the *largest* zero using signs only at two rational points.
The Wronskian makes Ai/B strictly decreasing up to zero. -/
theorem bracket {a b : ℝ} (ha : a^3 ≤ 13) (p : 0 < Ai.f (-a))
    (q : Ai.f (-b) < 0) : a < -z ∧ -z < b := by
  constructor
  · by_contra! h
    have left : -a ≤ z := by linarith
    have nb (y : ℝ) (hy : y ∈ Icc (-a) z) : B.f y < 0 := by
      have py := hy.2.trans_lt z_neg
      have u : -y ≤ a := by linarith [hy.1]
      simpa only [neg_neg] using B_negative (neg_pos.mpr py)
        ((pow_le_pow_left₀ (neg_pos.mpr py).le u 3).trans ha)
    have r : Ai.f z / B.f z ≤ Ai.f (-a) / B.f (-a) := by
      refine fall left (fun y hy => (Ai.df y).div (B.df y) (nb y hy).ne) ?_
      intro y hy
      exact div_nonpos_of_nonpos_of_nonneg (by linarith only [Ai_det y]) (sq_nonneg _)
    rw [at_zero,zero_div] at r
    exact (div_neg_of_pos_of_neg p (nb _ (left_mem_Icc.mpr left))).not_ge r
  · have e : -b < z := by
      rcases lt_trichotomy (-b) z with h|h|h
      · exact h
      · rw [h,at_zero] at q;exact False.elim (lt_irrefl _ q)
      · exact False.elim (q.not_ge (right_pos h).le)
    linarith

#print axioms remainder
#print axioms B_negative
#print axioms bracket
end AiryODE.Numeric
