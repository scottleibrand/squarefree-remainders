import AiryRaw

/-! The two log estimates in the original height H and charge variables.
The upper bound on time can be omitted in return for an error C + D n/H³. -/
noncomputable section
open Set Real MeasureTheory
namespace AiryODE

theorem log_control {x e c C d : ℝ} (hc : 0 < c) (hC : 0 < C)
    (a : c*exp (-d) ≤ exp e*x) (b : exp e*x ≤ C*exp d) :
    0 < x ∧ |log x + e| ≤ |log c|+|log C|+1+d := by
  have xp := pos_of_mul_pos_right ((mul_pos hc (exp_pos _)).trans_le a) (exp_pos e).le
  have lo := log_le_log (mul_pos hc (exp_pos _)) a
  have hi := log_le_log (mul_pos (exp_pos _) xp) b
  rw [log_mul hc.ne' (exp_pos _).ne', log_exp, log_mul (exp_pos _).ne' xp.ne', log_exp] at lo
  rw [log_mul (exp_pos _).ne' xp.ne',log_exp, log_mul hC.ne' (exp_pos _).ne',log_exp] at hi
  exact ⟨xp,abs_le.mpr ⟨by linarith only [lo,neg_le_abs (log c),abs_nonneg (log C)],
    by linarith only [hi,le_abs_self (log C),abs_nonneg (log c)]⟩⟩

variable {Ω : Type*} [MeasurableSpace Ω] {l b A M α V τ : ℝ}

/-- The unnormalized product. In this statement intervals are specified
in scaled units and the endpoint integral itself is unscaled. -/
theorem airy_log (hl : 0 < l) (hlb : l ≤ b) (ha : 0 < A) (hm : 0 ≤ M)
    (hα : 0 < α) (hv : 0 ≤ V) (I J : Region) (ht : 0 < τ) :
    ∃ C D H₀ : ℝ, 0 < C ∧ 0 < D ∧ 0 < H₀ ∧
    ∀ {ρ : Measure ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
      [ρ.InnerRegularCompactLTTop] [IsLocallyFiniteMeasure ρ] (_ : Grid ρ)
      {H : ℝ} (hH : 0 < H) (_ : H₀ ≤ H)
      (j : ℕ → Step ρ μ l b A M) (n : ℕ),
      (∀ i < n, α ≤ (j i).a) → tv j n ≤ V →
      let U := rawProduct j (inv_pos.mpr hH) n
      let B := endpoint j H⁻¹ n I J
      let e := energySum j n / H^2
      0 < ‖U‖ ∧ |log ‖U‖ + e| ≤ C+D*(n/H^3) ∧
      (τ*H^2 ≤ n → 0 < B ∧ |log B - log H + e| ≤ C+D*(n/H^3)) := by
  obtain ⟨c,D,δ,cp,dp,hδ,e⟩ := any_time (Ω := Ω) hl hlb ha hm hα hv I J ht
  let R := max 1 (I.size*J.size)
  have rp : 0 < R := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨|log c|+|log R|+1,D,δ⁻¹,by positivity,dp,by positivity,?_⟩
  intro ρ μ inst inst' inst'' grid H hH hH₀ j n low var
  have hh := inv_pos.mpr hH
  have small : H⁻¹ ≤ δ := by
    simpa only [one_div,inv_inv] using (one_div_le_one_div_of_le (inv_pos.mpr hδ) hH₀ :
      1/H ≤ 1/δ⁻¹)
  obtain ⟨a,b',u,y⟩ := e grid hh small j n low var
  have b1 := b'.trans (le_mul_of_one_le_left (exp_pos _).le (show 1 ≤ R from le_max_left _ _))
  have b2 := u.trans (mul_le_mul (show I.size*J.size ≤ R from le_max_right _ _)
    b' (norm_nonneg _) rp.le)
  have w : (H⁻¹)^2 * energySum j n = energySum j n/H^2 := by rw [inv_pow,mul_comm,div_eq_mul_inv]
  have t : (n:ℝ)*(H⁻¹)^3 = n/H^3 := by rw [inv_pow,div_eq_mul_inv]
  rw [norm_eq,w,t,neg_mul] at a
  rw [norm_eq,w,t] at b1
  have z := log_control cp rp a b1
  refine ⟨z.1,z.2,?_⟩
  intro enough
  have r : τ ≤ n*(H⁻¹)^2 := by
    rw [inv_pow,← div_eq_mul_inv,le_div_iff₀ (by positivity)]
    exact enough
  have b3 := y r
  rw [endpoint_eq grid,w,t,mul_left_comm] at b2
  rw [endpoint_eq grid,w,t,neg_mul,mul_left_comm H⁻¹] at b3
  have q := log_control cp rp b3 b2
  have xp := pos_of_mul_pos_right q.1 hh.le
  rw [log_mul hh.ne' xp.ne',log_inv,neg_add_eq_sub] at q
  exact ⟨xp,q.2⟩

#print axioms log_control
#print axioms airy_log
end AiryODE
