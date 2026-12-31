import AiryShape

/-! Uniform weighted bounds for the shifted profile and its first three derivatives. -/
noncomputable section
open Set Real
namespace AiryODE

def jets (t : ℝ) := |F t| + |G t| + |J t| + |K t|
@[fun_prop] theorem cJets : Continuous jets := by unfold jets; fun_prop
theorem jets_nonneg (t : ℝ) : 0 ≤ jets t := by unfold jets; positivity

theorem jets_tail {t : ℝ} (h : 1 ≤ z+t) : jets t ≤ 5 * exp (2*t) * F t := by
  have ht : 1 ≤ t := by linarith [z_neg]
  have ht0 := zero_le_one.trans ht
  have hr := zero_le_one.trans h
  have hf := F_nonneg ht0
  have e : 1+t ≤ exp t := by simpa [add_comm] using Real.add_one_le_exp t
  have u : √(z+t) ≤ t := by
    apply le_of_sq_le_sq _ ht0
    rw [Real.sq_sqrt hr]
    nlinarith [z_neg]
  have g : |G t| ≤ exp t * F t :=
    (vel_tail h).trans (mul_le_mul_of_nonneg_right (by linarith) hf)
  have j : |J t| ≤ exp t * F t := by
    rw [J,abs_mul,abs_of_nonneg hr,abs_of_nonneg hf]
    exact mul_le_mul_of_nonneg_right (by linarith [z_neg]) hf
  have k : |K t| ≤ F t + exp t * (exp t * F t) := by
    unfold K
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_nonneg hf, abs_mul, abs_of_nonneg hr]
    exact add_le_add le_rfl (mul_le_mul (by linarith [z_neg]) g (abs_nonneg _)
      (exp_pos _).le)
  unfold jets
  rw [abs_of_nonneg hf, two_mul, exp_add]
  have b := le_mul_of_one_le_left hf (one_le_exp_iff.mpr ht0)
  have c := le_mul_of_one_le_left (mul_nonneg (exp_pos t).le hf) (one_le_exp_iff.mpr ht0)
  linarith only [b,c,k,g,j]

theorem envelope (a : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ t ≥ -1, exp (Wt t/32+a*t) * jets t ≤ C := by
  let b := max (2-2*z) ((32*(a+3))^2)
  obtain ⟨D,_,d⟩ := compact_bound (a := -1) (b := b)
    (f := fun t => exp (Wt t/32+a*t) * jets t) (by fun_prop)
  refine ⟨max D 5, by positivity, fun t ht => ?_⟩
  by_cases lo : t ≤ b
  · exact (d t ⟨ht,lo⟩).trans (le_max_left _ _)
  have h := (max_le_iff.mp (show b ≤ t from (not_le.mp lo).le))
  have hr : 1 ≤ z+t := by linarith [h.1,z_neg]
  have ht1 : 1 ≤ t := by linarith [z_neg]
  have ht0 := zero_le_one.trans ht1
  have hs : 32*(a+3) ≤ √t := by
    apply le_of_sq_le_sq _ (sqrt_nonneg _)
    rw [sq_sqrt ht0]; exact h.2
  have hs' : √t / 2 ≤ √(z+t) := by
    apply le_of_sq_le_sq _ (sqrt_nonneg _)
    rw [div_pow, sq_sqrt ht0,sq_sqrt (zero_le_one.trans hr)]
    linarith [h.1]
  have q : Wt t/32+a*t+2*t + -((z+t)*√(z+t))/4 ≤ 0 := by
    have r := mul_le_mul (show t/2 ≤ z+t by linarith [h.1]) hs'
      (by positivity) (zero_le_one.trans hr)
    unfold Wt
    linarith only [r,mul_le_mul_of_nonneg_left hs ht0,ht1]
  have f : F t ≤ exp (-((z+t)*√(z+t))/4) := tail (zero_le_one.trans hr)
  refine (mul_le_mul_of_nonneg_left ((jets_tail hr).trans
    (mul_le_mul_of_nonneg_left f (by positivity))) (exp_pos _).le).trans ?_
  have p := mul_le_mul_of_nonneg_left (exp_le_one_iff.mpr q) (show (0:ℝ) ≤ 5 by norm_num)
  rw [exp_add,exp_add] at p
  linarith only [p,le_max_right D (5:ℝ)]

#print axioms envelope
end AiryODE

namespace AiryODE
theorem jets_decay (a : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ t ≥ -1, jets t ≤ C*exp (-a*t) := by
  obtain ⟨C,hC,h⟩ := envelope a
  refine ⟨C,hC,fun t ht => ?_⟩
  have z0 : 0 ≤ Wt t := by
    rcases le_total 0 t with ht'|ht'
    · exact (Wt_pos ht').le
    · simp only [Wt,Real.sqrt_eq_zero_of_nonpos ht',mul_zero]; linarith
  rw [neg_mul,exp_neg,← div_eq_mul_inv,le_div_iff₀ (exp_pos _),mul_comm]
  exact le_trans (mul_le_mul_of_nonneg_right (exp_le_exp.mpr (by linarith))
    (jets_nonneg _)) (h t ht)

def weight (l y : ℝ) := Wt y / (32 * Wt l⁻¹)
theorem weight_pos {l y : ℝ} (hl : 0 < l) (hy : 0 ≤ y) :
    0 < weight l y := div_pos (Wt_pos hy) (mul_pos (by norm_num) (Wt_pos (by positivity)))

theorem uniform_envelope {l : ℝ} (hl : 0 < l) (a : ℝ) (ha : 0 ≤ a) :
    ∃ C : ℝ, 0 < C ∧ ∀ r ≥ l, ∀ y ≥ 0,
      exp (weight l y) * jets (r*y) ≤ C * exp (-a*y) := by
  obtain ⟨C,hc,b⟩ := envelope (a/l)
  refine ⟨C,hc,fun r hr y hy => ?_⟩
  have t := mul_nonneg (hl.le.trans hr) hy
  have w : Wt y ≤ Wt l⁻¹ * Wt (r*y) := by
    have e : y ≤ l⁻¹*(r*y) := (le_inv_mul_iff₀ hl).mpr
      (mul_le_mul_of_nonneg_right hr hy)
    exact (Wt_mono hy e).trans (Wt_mul (by positivity) t)
  have s : weight l y ≤ Wt (r*y)/32 := by
    unfold weight
    apply (div_le_iff₀ (mul_pos (by norm_num) (Wt_pos (by positivity)))).mpr
    linarith only [w]
  have v : a*y ≤ (a/l)*(r*y) := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hl]
    linarith only [mul_le_mul_of_nonneg_left hr (mul_nonneg ha hy)]
  rw [neg_mul,exp_neg,← div_eq_mul_inv,le_div_iff₀ (exp_pos _),mul_right_comm,← exp_add]
  exact le_trans (mul_le_mul_of_nonneg_right
    (exp_le_exp.mpr (add_le_add s v)) (jets_nonneg _)) (b _ (by linarith))

#print axioms uniform_envelope
end AiryODE
