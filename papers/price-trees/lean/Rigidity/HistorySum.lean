import Rigidity.HistoryMoment

/-! Tree-transfer, summing the histories. Bin i measures how many whole
logarithmic cells before S_i we first see pivot i. The multiplicity m can
pay for the whole chain of rational spans and endpoint conventions. -/
namespace Rigidity
open Finset Real
open scoped Classical
noncomputable section

variable {H : Type} [Fintype H] {d m n : ℕ}

theorem history_geometric (j : H ↪ Fin m × (Fin d → Fin n)) {a : ℝ} (ha : 0 < a) :
    (∑ u, exp (-(∑ i, ((j u).2 i).val : ℝ) * a)) ≤
      (m : ℝ) * (1 / (1-exp (-a)))^d := by
  let f (i : Fin d) (b : Fin n) := exp (-a) ^ b.val
  have hg : (∑ b : Fin n, exp (-a) ^ b.val) ≤ 1 / (1-exp (-a)) := by
    have hp : 0 < 1-exp (-a) := sub_pos.mpr (exp_lt_one_iff.mpr (by linarith))
    rw [Fin.sum_univ_eq_sum_range (fun i => exp (-a) ^ i),le_div_iff₀ hp]
    linarith [geom_sum_mul (exp (-a)) n,pow_nonneg (exp_pos (-a)).le n]
  have h (b : Fin d → Fin n) :
      exp (-(∑ i, (b i).val : ℝ) * a) = ∏ i, f i (b i) := by
    rw [neg_mul, ← mul_neg, sum_mul, exp_sum]
    simp only [f,exp_nat_mul]
  simp_rw [h]
  let F (x : Fin m × (Fin d → Fin n)) := ∏ i, f i (x.2 i)
  change (∑ u, F (j u)) ≤ _
  rw [← sum_image j.injective.injOn]
  refine (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun x _ _ =>
    prod_nonneg (fun i _ => pow_nonneg (exp_pos _).le _))).trans ?_
  rw [Fintype.sum_prod_type]
  simp only [← Fintype.prod_sum f,f,prod_const,card_univ,Fintype.card_fin,sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (sum_nonneg fun _ _ => pow_nonneg (exp_pos _).le _) hg _) (by positivity)

/-- No sum over histories remains as a hypothesis. The same error budgets
A and E apply to every history. The geometry may depend on the scale. -/
theorem history_sum_bound (j : H ↪ Fin m × (Fin d → Fin n)) (q T loss : H → ℝ)
    {A E θ ε V : ℝ} (ht : 0 < θ) (he : 0 < ε) (_hv : 0 < V)
    (hq : ∀ u, 0 ≤ q u) (hp : ∀ u, q u ≤ exp (A - T u))
    (hl : ∀ u, loss u ≤ θ * (E - (log V - T u) - ε * (∑ i, ((j u).2 i).val : ℝ))) :
    (∑ u, (q u)^θ * exp (loss u)) ≤
      exp ((A + E - log V)*θ) * ((m:ℝ) * (1/(1-exp (-(ε*θ))))^d) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (history_geometric j (mul_pos he ht)) (exp_pos ((A+E-log V)*θ)).le)
  rw [mul_sum]
  refine sum_le_sum fun u _ => ?_
  refine (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (hq u) (hp u) ht.le)
    (exp_pos (loss u)).le).trans ?_
  rw [← Real.exp_mul,← exp_add,← exp_add,exp_le_exp]
  linarith [hl u]

end
end Rigidity
