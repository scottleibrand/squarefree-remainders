import PeakTransfer
import Separation

open MeasureTheory Real DeltaLimit StickFour Filter Topology Finset
noncomputable section
namespace PeakUpper

def Z (ω : Path) (t : ℝ) := ‖bits (piece ω) (t/(2*π))‖

lemma bit_angle (t p : ℝ) :
    ‖bit (t/(2*π)) p‖ = |cos (t*p/2)| := by
  have h : 2*π*(t/(2*π))*(-p) = -(t*p) := by
    rw [mul_div_cancel₀ _ (by positivity : 2*π ≠ 0)]
    ring
  have ha : ‖bit (t/(2*π)) p‖ ^ 2 = (2+2*cos (t*p))/2^2 := by
    unfold bit phase
    rw [h,norm_div,div_pow,Complex.norm_ofNat]
    change primeAmp (-(t*p)) ^ 2 / 2^2 = _
    rw [amp_sq,cos_neg]
  apply (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).mp
  rw [ha,sq_abs]
  linarith [show cos (t*p) = 2*cos (t*p/2)^2-1 by
    rw [← cos_two_mul,show 2*(t*p/2)=t*p by ring]]

lemma zlim (ω : Path) (t : ℝ) :
    Tendsto (fun n => ∏ i ∈ range n, |cos (t*piece ω i/2)|) atTop (𝓝 (Z ω t)) := by
  simpa only [norm_prod,bit_angle,Z] using
    (DivisorProfile.summable_bits (piece_summable ω) (t/(2*π))).norm

lemma z_unit (ω : Path) (t : ℝ) : Z ω t ∈ Set.Icc (0:ℝ) 1 := by
  refine ⟨norm_nonneg _,le_of_tendsto (zlim ω t) ?_⟩
  filter_upwards with n
  exact prod_le_one₀ (fun _ _ => abs_nonneg _) (fun _ _ => abs_cos_le_one _)

lemma z_break (ω : Path) (t : ℝ) :
    Z ω t = |cos (t*(ω 0:ℝ)/2)| * Z (rest ω) (t*(1-(ω 0:ℝ))) := by
  apply tendsto_nhds_unique ((zlim ω t).comp (tendsto_add_atTop_nat 1))
  simp only [Function.comp_def,prod_range_succ',piece_zero,piece_succ,← mul_assoc]
  rw [mul_comm |cos _|]
  exact (zlim (rest ω) (t*(1-(ω 0:ℝ)))).mul_const _

#print axioms z_break
end PeakUpper
