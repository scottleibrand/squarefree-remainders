import CapCDF
namespace CapHistory
open MeasureTheory Real Set PDF AiryClock
noncomputable section

/-- Strip the waiting density against the last arrival's no-jump term.
The indicator is needed even for functions vanishing after the end. -/
theorem strip (t T : ℝ) (f : ℝ → ℝ) :
    (∫ s, (if t+s ≤ T then exp (t+s-T) * f (t+s) else 0) ∂(delay zero_lt_one).law) =
      if t ≤ T then exp (t-T) * ∫ u in t..T, f u else 0 := by
  rw [delayEval]
  have eq : (fun s => gap 1 s * (if t+s ≤ T then exp (t+s-T) * f (t+s) else 0)) =
      (Iic (T-t)).indicator (fun s => exp (t-T)* f (t+s)) := by
    funext s
    by_cases h : t+s ≤ T
    · rw [ite_eq_left h,indicator_of_mem (show s ∈ Iic (T-t) by exact (by linarith : s ≤ T-t))]
      rw [gap,one_mul,← mul_assoc,← exp_add]
      congr 2
      ring
    rw [ite_eq_right h,indicator_of_notMem (show s ∉ Iic (T-t) by exact (by linarith : ¬s ≤ T-t)),
      mul_zero]
  rw [eq,setIntegral_indicator measurableSet_Iic,Ioi_inter_Iic]
  split
  next h =>
    rw [integral_const_mul,← intervalIntegral.integral_of_le (sub_nonneg.mpr h),
      intervalIntegral.integral_comp_add_left,add_zero,add_sub_cancel]
  next h => simp [Ioc_eq_empty_of_le (sub_nonpos.mpr (not_le.mp h).le)]

def remaining (g : ℕ → ℝ → ℝ) (T : ℝ) (i : ℕ) (t : ℝ) := ∫ u in t..T, g i u

def firstDensity (g : ℕ → ℝ → ℝ) (T : ℝ) (S : Finset ℕ) (u : ℝ) :=
  ∑ i ∈ S, (∏ j ∈ S.erase i, remaining g T j u) * g i u

lemma remainingDeriv {g : ℕ → ℝ → ℝ} (c : ∀ i, Continuous (g i)) (T : ℝ)
    (i : ℕ) (t : ℝ) : HasDerivAt (remaining g T i) (-g i t) t :=
  intervalIntegral.integral_hasDerivAt_left ((c i).intervalIntegrable ..)
    (c i).stronglyMeasurable.stronglyMeasurableAtFilter (c i).continuousAt

/-- Summing over which box was hit first recovers the complete product.
The identity is an elementary FTC for a product of tail integrals. -/
theorem firstArrival {g : ℕ → ℝ → ℝ} (c : ∀ i, Continuous (g i))
    (T t : ℝ) (S : Finset ℕ) (ne : S.Nonempty) :
    (∫ u in t..T, firstDensity g T S u) = ∏ i ∈ S, remaining g T i t := by
  have d (u : ℝ) : HasDerivAt (fun x => ∏ i ∈ S, remaining g T i x)
      (-firstDensity g T S u) u := by
    simpa only [smul_eq_mul,mul_neg,Finset.sum_neg_distrib,firstDensity] using
      HasDerivAt.fun_finsetProd (u:=S) (fun i _ => remainingDeriv c T i u)
  have cc (i) : Continuous (remaining g T i) :=
    continuous_iff_continuousAt.mpr fun x => (remainingDeriv c T i x).continuousAt
  have ci : Continuous (firstDensity g T S) := by
    unfold firstDensity
    fun_prop
  have a := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=t) (b:=T)
    (fun u _ => d u) (ci.neg.intervalIntegrable ..)
  obtain ⟨i,hi⟩ := ne
  have z : (∏ j ∈ S, remaining g T j T) = 0 :=
    Finset.prod_eq_zero hi (by simp [remaining])
  rw [intervalIntegral.integral_neg,z,zero_sub] at a
  exact neg_injective a

end
end CapHistory
#print axioms CapHistory.strip
#print axioms CapHistory.firstArrival
