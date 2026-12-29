import CenterPrimes

/-! The exact limiting contribution forced by the prime interval. -/
open Finset Filter Topology Real MeasureTheory
noncomputable section
namespace CenterWindow
open DivisorMean

def gain (a b : ℝ) : ℝ :=
  log (b/a) - (1+2*errC/a) * (1-(b/a)⁻¹)

lemma layer_major {a b u : ℝ} (ha : 0 < a) (hu : u ∈ Set.Icc a b) :
    1/u - (a+2*errC)*(1/u^2) ≤ ∑ p ∈ large a b, layer b p u := by
  have h := ha.trans_le hu.1
  have l := (abs_le.mp (first_bound (one_le_exp h.le))).1
  have r := (abs_le.mp (first_bound (one_le_exp ha.le))).2
  rw [log_exp] at l r
  rw [layer_sum hu]
  have e : u - (a+2*errC) ≤ first (exp u) - first (exp a) := by linarith
  apply le_trans _ (mul_le_mul_of_nonneg_right e (by positivity : 0 ≤ 1/u^2))
  exact le_of_eq (by field_simp)

theorem prime_share {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) : gain a b ≤ primeShare a b := by
  have h0 := ha.trans_le hab
  have h1 : IntegrableOn (fun u : ℝ => 1/u) (Set.Icc a b) := by
    simpa only [pow_one] using (reciprocal_ct (b:=b) ha 1).integrableOn_Icc (μ:=volume)
  have h2 : IntegrableOn (fun u : ℝ => (a+2*errC)*(1/u^2)) (Set.Icc a b) :=
    (reciprocal_ct ha 2).integrableOn_Icc.const_mul _
  have hs : ∀ p ∈ large a b, IntegrableOn (layer b p) (Set.Icc a b) :=
    fun p _ => layer_int ha p
  have h3 : IntegrableOn (fun u => ∑ p ∈ large a b, layer b p u) (Set.Icc a b) :=
    integrable_finsetSum _ hs
  have h4 : 0 ∉ Set.uIcc a b := by
    rw [Set.uIcc_of_le hab]
    exact fun h => ha.not_ge h.1
  calc
    gain a b = ∫ u in Set.Icc a b, 1/u - (a+2*errC)*(1/u^2) := by
      rw [integral_sub h1 h2,integral_const_mul,reciprocal_integral ha hab,
        integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hab,integral_one_div h4,
        gain,inv_div]
      field_simp
    _ ≤ ∫ u in Set.Icc a b, ∑ p ∈ large a b, layer b p u :=
      setIntegral_mono_on (Integrable.sub h1 h2) h3 measurableSet_Icc (fun _ => layer_major ha)
    _ = _ := by
      rw [integral_finsetSum _ hs,primeShare]
      exact sum_congr rfl fun _ hp => layer_eq ha hp

theorem gain_limit (w v : ℝ) :
    Tendsto (fun t : ℝ => gain (t+w) (2*t-v)) atTop (𝓝 (log 2 - 1/2)) := by
  have h : Tendsto (fun t : ℝ => t+w) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_id
  have e : Tendsto (fun t : ℝ => (2*t-v)/(t+w)) atTop (𝓝 2) := by
    have he := (h.const_div_atTop (2*w+v)).const_sub 2
    rw [sub_zero] at he
    apply he.congr'
    filter_upwards [h.eventually (eventually_gt_atTop 0)] with t ht
    field_simp
    ring
  have u := (e.log (by norm_num)).sub (((h.const_div_atTop (2*errC)).const_add 1).mul
    ((e.inv₀ (by norm_num)).const_sub 1))
  rw [show (1+(0:ℝ))*(1-2⁻¹) = 1/2 by norm_num] at u
  exact u

#print axioms prime_share
#print axioms gain_limit

end CenterWindow
