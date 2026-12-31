import AiryPrefix
namespace AiryClock
open Real Finset MeasureTheory
noncomputable section

def entropy (v l : ℝ) := v/l-1-log (v/l)
def cost (v : ℝ) (l : ℕ → ℝ) (n : ℕ) := ∑ i ∈ range n, entropy v (l i)
def area (l Y : ℕ → ℝ) (n : ℕ) :=
  ∑ i ∈ range n, (l (i+1)-l i)*Y (i+1)

theorem single_ratio {l v : ℝ} (hv : 0 < v) (hl : 0 < l) (z : ℝ) :
    gap v z = exp (-(entropy v l) - (v-l)*(z-1/l))*gap l z := by
  unfold gap entropy
  have e : -(v/l-1-log (v/l)) - (v-l)*(z-1/l) =
      log (v/l) + (-v*z - -l*z) := by field_simp; ring
  rw [e,exp_add,exp_log (by positivity),exp_sub]
  field_simp

theorem sum_charge (l z Y : ℕ → ℝ) (n : ℕ)
    (step : ∀ i, Y (i+1) = Y i + z i - 1/l i) :
    (∑ i ∈ range n, (l n-l i)*(z i-1/l i)) =
      area l Y n - (l n-l 0)*Y 0 := by
  have a : ∀ i, z i-1/l i = Y (i+1)-Y i := fun i => by rw [step];ring
  simp_rw [a,sub_mul (l n) _ (Y _ - Y _)]
  rw [sum_sub_distrib,← mul_sum,sum_range_sub]
  have e : ∀ i, l i*(Y (i+1)-Y i) =
      (l (i+1)*Y (i+1)-l i*Y i) - (l (i+1)-l i)*Y (i+1) := fun _ => by ring
  simp_rw [e]
  rw [sum_sub_distrib,sum_range_sub (fun i => l i*Y i)]
  unfold area
  ring

theorem likelihood {v : ℝ} (hv : 0 < v) (l z Y : ℕ → ℝ) (n : ℕ)
    (hl : ∀ i, 0 < l i) (endRate : l n = v)
    (step : ∀ i, Y (i+1) = Y i + z i - 1/l i) :
    (∏ i ∈ range n, gap v (z i)) =
      exp (-cost v l n + (v-l 0)*Y 0) *
      (exp (-area l Y n) * ∏ i ∈ range n, gap (l i) (z i)) := by
  have eq (i) := single_ratio hv (hl i) (z i)
  simp_rw [eq]
  rw [prod_mul_distrib,← Real.exp_sum,sum_sub_distrib,sum_neg_distrib]
  have h := sum_charge l z Y n step
  rw [endRate] at h
  unfold cost
  rw [h,← mul_assoc,← exp_add]
  ring_nf

/-- Integrate on any feasible set, allowing slack in the initial shift. -/
theorem barrier_change {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (E : Set Ω)
    {v : ℝ} (hv : 0 < v) (l : ℕ → ℝ) (n : ℕ) (hl : ∀ i, 0 < l i)
    (endRate : l n = v) (z Y : Ω → ℕ → ℝ) (b : ℝ)
    (start : ∀ x, Y x 0 = b)
    (step : ∀ x i, Y x (i+1) = Y x i + z x i - 1/l i) :
    (∫ x in E, ∏ i ∈ range n, gap v (z x i) ∂μ) =
     exp (-cost v l n + (v-l 0)*b) *
       ∫ x in E, exp (-area l (Y x) n) * ∏ i ∈ range n, gap (l i) (z x i) ∂μ := by
  rw [← integral_const_mul]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro x
  dsimp only
  rw [likelihood hv l _ (Y x) n hl endRate (step x), start x]
end
end AiryClock
#print axioms AiryClock.barrier_change
