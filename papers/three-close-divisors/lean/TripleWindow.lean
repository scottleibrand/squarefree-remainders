import TripleSlice
namespace TripleCount
open MeasureTheory Finset Real
open scoped ENNReal
noncomputable section

def totalGap {n : ℕ} (x : Times n) := ∑ i, x i
def factorialDensity (k : ℕ) (t : ℝ) := ENNReal.ofReal (t^k / k.factorial)
def iidWeight {n : ℕ} (v : ℝ) (x : Times n) := ∏ i, v * exp (-(v*x i))

theorem gapMap (k : ℕ) {E : Set ℝ} (he : MeasurableSet E) (pos : ∀ t ∈ E, 0 ≤ t) :
    (MeasureTheory.volume.restrict (shell (k+1) E)).map totalGap =
      (MeasureTheory.volume.restrict E).withDensity (factorialDensity k) := by
  have hm : Measurable (totalGap (n:=k+1)) := by unfold totalGap;fun_prop
  ext S hs
  rw [Measure.map_apply hm hs,Measure.restrict_apply (hm hs),withDensity_apply _ hs,
    Measure.restrict_restrict hs]
  have e : totalGap ⁻¹' S ∩ shell (k+1) E = shell (k+1) (S ∩ E) := by
    ext x
    simp only [shell,Set.mem_inter_iff,Set.mem_preimage,totalGap,Set.mem_ofPred_eq]
    tauto
  rw [e,slice k (hs.inter he)]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem (hs.inter he)] with t ht using simplexVolume k (pos t ht.2)

lemma iidEq {n : ℕ} (v : ℝ) (x : Times n) :
    iidWeight v x = v^n * exp (-(v*totalGap x)) := by
  rw [iidWeight,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,
    ←exp_sum,sum_neg_distrib,←mul_sum,totalGap]

theorem gapIntegral (k : ℕ) (v : ℝ) {E : Set ℝ} (he : MeasurableSet E) (pos : ∀ t ∈ E, 0 ≤ t) :
    (∫ x in shell (k+1) E, iidWeight v x) = ∫ t in E, erlang v k t := by
  let f (t : ℝ) := v^(k+1)*exp (-(v*t))
  have m : Measurable (totalGap (n:=k+1)) := by unfold totalGap;fun_prop
  have u : Continuous f := by unfold f;fun_prop
  have b : Measurable (factorialDensity k) := by unfold factorialDensity;fun_prop
  simp_rw [iidEq]
  change (∫ x in shell (k+1) E, f (totalGap x)) = _
  rw [←integral_map m.aemeasurable u.aestronglyMeasurable,gapMap _ he pos,
    integral_withDensity_eq_integral_toReal_smul b
      (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem he] with t ht
  have z := pos t ht
  rw [smul_eq_mul,factorialDensity,ENNReal.toReal_ofReal (by positivity),erlang,
    StefWalk.mass,mul_pow]
  unfold f
  ring

theorem endpointProbability {k : ℕ} (hk : 0 < k) {v t D : ℝ} (hv : 0 < v)
    (lo : (k:ℝ)/2 ≤ v*(t-1))
    (near : ∀ x ∈ Set.Icc (t-1) t, (v*x-k)^2 ≤ D^2*k) :
    let P := ∫ x in shell (k+1) (Set.Icc (t-1) t), iidWeight v x
    v*exp (-2-2*D^2) ≤ P*√(k:ℝ) ∧ P*√(k:ℝ) ≤ v := by
  have ht : 0 ≤ t-1 := nonneg_of_mul_nonneg_right
    ((show 0 ≤ (k:ℝ)/2 by positivity).trans lo) hv
  rw [gapIntegral k v measurableSet_Icc (fun _ h => ht.trans h.1),
    integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le (by linarith : t-1 ≤ t)]
  exact unitBand hk hv lo near

end
end TripleCount
#print axioms TripleCount.gapMap
#print axioms TripleCount.gapIntegral
#print axioms TripleCount.endpointProbability
