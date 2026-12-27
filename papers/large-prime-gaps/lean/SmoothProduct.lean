import SmoothReciprocal

namespace Protected.Moment
open Finset Real
noncomputable section

theorem combined {k q : ℕ} (kp : 0 < k) (hq : q.Prime) (y n : ℕ) :
    (∏ p ∈ past q, cost (rate y p) k n) ≤
      exp ((2:ℝ)^k * (26 + 8*(k:ℝ)^2 + 32*log (2*log q))) := by
  let f := fun p : ℕ => (if p < 2*2^k then 5 + 4*(k:ℝ)^2 else 0)
  have c : (∑ p ∈ past q, f p) ≤ 2 * (2:ℝ)^k * (5 + 4*(k:ℝ)^2) := by
    have H : (past q).filter (fun p => p < 2*2^k) ⊆ range (2*2^k) :=
      fun _ hp => mem_range.mpr (mem_filter.mp hp).2
    have lim := card_le_card H
    rw [card_range] at lim
    dsimp [f]
    rw [←sum_filter,sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast lim) (by positivity)
  have r := recip q hq.two_le (past q)
    (fun _ h => ⟨(in_past.mp h).2,(in_past.mp h).1.le⟩)
  have acc := mul_le_mul_of_nonneg_left r (by positivity : 0 ≤ 4*(2:ℝ)^k)
  let g := fun p : ℕ => f p + 4*(2:ℝ)^k / p
  have H : (∏ p ∈ past q, cost (rate y p) k n) ≤ ∏ p ∈ past q, exp (g p) :=
    prod_le_prod₀ (fun _ _ => cost_nn ..) (fun p h => local_exp kp (in_past.mp h).2)
  refine H.trans ?_
  rw [←Real.exp_sum,exp_le_exp]
  have eq (p : ℕ) : g p = f p + 4*(2:ℝ)^k*(1/p) := by unfold g;ring
  simp_rw [eq]
  rw [sum_add_distrib,←mul_sum]
  linarith

theorem suppress (a : ℝ) (ha : a < 1) (C : ℝ) :
    ∀ᶠ t : ℝ in Filter.atTop, exp (a*t) * (C*t^2) ≤ exp t := by
  have b : 0 < 1-a := by linarith
  have h := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp
    (Filter.tendsto_id.const_mul_atTop b)
  have u := (h.const_mul (C / (1-a)^2)).eventually (gt_mem_nhds
    (by simp : (C/(1-a)^2) * 0 < 1))
  filter_upwards [u] with t ht
  change C/(1-a)^2 * (((1-a)*t)^2 * exp (-((1-a)*t))) < 1 at ht
  rw [show -((1-a)*t) = a*t-t by ring, exp_sub, mul_pow, ←mul_assoc, ←mul_assoc,
    div_mul_cancel₀ _ (by positivity : (1-a)^2 ≠ 0)] at ht
  have z : (C * t^2) * exp (a*t) / exp t < 1 := by rwa [div_eq_mul_inv,mul_assoc,←div_eq_mul_inv]
  rw [div_lt_iff₀ (exp_pos _),one_mul,mul_comm] at z
  exact z.le

#print axioms combined
#print axioms suppress
end
end Protected.Moment
