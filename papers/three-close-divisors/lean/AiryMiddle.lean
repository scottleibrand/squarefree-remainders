import AiryOrder

/-! The spectral upper bound on a subinterval with arbitrary L² ends.
The input at this stage need not obey a variation estimate. -/
noncomputable section
open Set Real MeasureTheory
namespace AiryODE.Smoothing
variable {X : Type*} [MeasurableSpace X] {ρ : Measure ℝ}
  [IsLocallyFiniteMeasure ρ] [ρ.InnerRegularCompactLTTop]
  {m : Model ρ X} {α A u v M h T : ℝ} {n : ℕ} {f g : ℝ → ℝ}

def debit (α A v M T : ℝ) := T*unitCost (dilation α v) A M/2

theorem middle (ha : 0 < α) (hA : 0 < A) (hu : 0 < u) (hv : 0 < v)
    (hm : 0 ≤ M) (hh : 0 < h) (hs : h ≤ 1) (j : ℕ → Jump m α A u v M)
    (i : ℕ) (ht : n*h^3 ≤ T) (mg : Measurable g)
    (a : MemLp f 2 ρ) (b : MemLp g 2 ρ) :
    Integrable (fun x => f x*Jump.path j h g i n x) ρ ∧
    (∫ x, f x*Jump.path j h g i n x ∂ρ) ≤
      ‖a.toLp f‖ * (exp (debit α A v M T - h^2*Jump.bill j i n) * ‖b.toLp g‖) := by
  let p := fun k => (Jump.back j i n k).entry ha hu
  let J := Entry.lift p
  let U := rawProduct J hh n
  have x : ⇑(U (b.toLp g)) =ᵐ[ρ] Jump.path j h g i n := by
    rw [Jump.path_eval j ha hu]
    have y := product_ae m.grid J hh n (b.toLp g) mg b.coeFn_toLp
    rw [show scalar J h g n = Entry.evaluate p h g n from Entry.evaluate_eq p h mg n] at y
    exact y
  have z : (fun t => f t * U (b.toLp g) t) =ᵐ[ρ] fun t => f t*Jump.path j h g i n t :=
    x.mono (fun _ e => congrArg (_ * ·) e)
  have q : energySum J n = Jump.bill j i n := by
    rw [Entry.total_eq]
    simpa only [Entry.total,p,Jump.entry,energy,Jump.exponent,one_pow,div_one] using Jump.back_bill j i n 1
  have o := uniform_upper J hh hs n ht (unitCost_pos (dilation_pos ha hv) hA hm).le
  rw [norm_eq,q] at o
  have r : ‖U‖ ≤ exp (debit α A v M T - h^2*Jump.bill j i n) := by
    rw [exp_sub,le_div_iff₀ (exp_pos _),mul_comm]
    exact o
  refine ⟨(a.integrable_mul (Lp.memLp _)).congr z,?_⟩
  rw [← integral_congr_ae z]
  exact (pair_bound a _).trans (mul_le_mul_of_nonneg_left
    ((U.le_of_opNorm_le r _)) (norm_nonneg _))

#print axioms middle
end AiryODE.Smoothing

namespace AiryODE.Smoothing
variable {X : Type*} [MeasurableSpace X] {ρ : Measure ℝ}
  {m : Model ρ X} {α A u v M h T : ℝ} {n : ℕ}

theorem energy_le {a d : ℝ} (ha : 0 < a) (haA : a ≤ A) (hd : 0 < d) (hdv : d ≤ v) :
    energy a d ≤ energy A v := by
  refine mul_le_mul_of_nonneg_left ?_ (neg_pos.mpr z_neg).le
  unfold root3
  exact rpow_le_rpow (by positivity)
    (div_le_div_of_nonneg_right (mul_le_mul haA (pow_le_pow_left₀ hd.le hdv 2)
      (sq_nonneg _) (ha.le.trans haA)) (by norm_num)) (by positivity)

theorem bill_le (ha : 0 < α) (hu : 0 < u) (j : ℕ → Jump m α A u v M) (i n : ℕ) :
    Jump.bill j i n ≤ n*energy A v := by
  unfold Jump.bill
  simpa only [Finset.sum_const,Finset.card_range,nsmul_eq_mul] using
    Finset.sum_le_sum (s := Finset.range n) (fun k _ =>
      energy_le (ha.trans_le (j (i+k)).variance.1) (j (i+k)).variance.2
        (hu.trans_le (j (i+k)).charge.1) (j (i+k)).charge.2)

#print axioms bill_le
end AiryODE.Smoothing
