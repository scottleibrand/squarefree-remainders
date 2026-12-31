import TripleEnvelope
namespace TripleCount
open Real MeasureTheory Finset
noncomputable section

/-- With the total z held fixed, dilate the first r gaps by b. The
remaining k+1 gaps have simplex density proportional to (z-b*y)^k.
The logarithmic gain has a uniform lower bound across the terminal band. -/
theorem dilation {b y z η : ℝ} {r k : ℕ} (hb : 1 < b) (hy : 0 ≤ y)
    (hz : b*y < z) (he : 0 ≤ η)
    (spare : η*z ≤ r*z-((r:ℝ)+k)*b*y) :
    exp ((b-1)/b * η) * (z-y)^k ≤ b^r * (z-b*y)^k := by
  have bp : 0 < b := by linarith
  have p : 0 < z-b*y := by linarith
  have q : 0 < z-y := by nlinarith
  have first : (b-1)/b ≤ log b := by
    have g := log_le_sub_one_of_pos (inv_pos.mpr bp)
    rw [log_inv] at g
    rw [sub_div,div_self bp.ne',one_div]
    linarith
  have snd : -((b-1)*y)/(z-b*y) ≤ log (z-b*y) - log (z-y) := by
    have g := log_le_sub_one_of_pos (div_pos q p)
    rw [log_div q.ne' p.ne'] at g
    have eq : -((b-1)*y)/(z-b*y) = 1-(z-y)/(z-b*y) := by field_simp;ring
    rw [eq];linarith
  rw [←log_le_log_iff (by positivity) (by positivity),log_mul (exp_pos _).ne' (pow_pos q _).ne',
    log_exp,log_mul (pow_pos bp _).ne' (pow_pos p _).ne',log_pow,log_pow,log_pow]
  have a : (b-1)/b*η ≤ r*((b-1)/b) + k*(-((b-1)*y)/(z-b*y)) := by
    have h : η*(z-b*y) ≤ r*z-((r:ℝ)+k)*b*y := by linarith only [spare,mul_nonneg he (mul_nonneg bp.le hy)]
    field_simp
    linarith only [h]
  linarith only [a,mul_le_mul_of_nonneg_left first (Nat.cast_nonneg r),
    mul_le_mul_of_nonneg_left snd (Nat.cast_nonneg k)]

def continuation (v t : ℝ) (k : ℕ) {r : ℕ} (x : Times r) :=
  iidWeight v x * ∫ y in shell (k+1) (Set.Icc (t-totalGap x-1) (t-totalGap x)), iidWeight v y

lemma express (v t : ℝ) (k : ℕ) {r : ℕ} (x : Times r) (hy : totalGap x ≤ t-1) :
    continuation v t k x = ∫ z in (t-1)..t,
      v^(r+k+1)*exp (-(v*z))/(k.factorial:ℝ) * (z-totalGap x)^k := by
  have h : 0 ≤ t-totalGap x-1 := by linarith
  rw [continuation,gapIntegral k v measurableSet_Icc (fun _ hx => h.trans hx.1),
    integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le (by linarith : t-totalGap x-1 ≤ t-totalGap x),
    show t-totalGap x-1 = t-1-totalGap x by ring,← intervalIntegral.integral_comp_sub_right,
    ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro z _
  dsimp only
  unfold erlang StefWalk.mass
  rw [iidEq,show -(v*z) = -(v*totalGap x) + -(v*(z-totalGap x)) by ring,
    exp_add,mul_pow,pow_succ,pow_add]
  ring

theorem moreMass {r k : ℕ} {v t b η : ℝ} (hv : 0 < v) (hb : 1 < b) (he : 0 ≤ η)
    (x : Times r) (hy : 0 ≤ totalGap x) (hz : b*totalGap x < t-1)
    (spare : η*(t-1) ≤ r*(t-1)-((r:ℝ)+k)*b*totalGap x) :
    exp ((b-1)/b*η)*continuation v t k x ≤ b^r * continuation v t k (b • x) := by
  have eq : totalGap (b • x) = b*totalGap x := by simp [totalGap,mul_sum]
  have bp : 0 < b := by linarith
  have pos : 0 < t-1 := by nlinarith
  have er : η ≤ r := by
    apply le_of_mul_le_mul_right _ pos
    exact spare.trans (sub_le_self _ (by positivity))
  rw [express _ _ _ x (by nlinarith),express _ _ _ _ (by rw [eq];exact hz.le),
    eq,←intervalIntegral.integral_const_mul,←intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on (by linarith)
    (Continuous.intervalIntegrable (by fun_prop) _ _) (Continuous.intervalIntegrable (by fun_prop) _ _) ?_
  intro z hx
  have s : η*z ≤ r*z-((r:ℝ)+k)*b*totalGap x := by
    nlinarith only [spare,mul_nonneg (sub_nonneg.mpr er) (sub_nonneg.mpr hx.1)]
  rw [mul_left_comm,mul_left_comm (b^r)]
  exact mul_le_mul_of_nonneg_left (dilation hb hy (hz.trans_le hx.1) he s) (by positivity)
end
end TripleCount
#print axioms TripleCount.dilation
#print axioms TripleCount.moreMass

namespace TripleCount
open Real MeasureTheory
open scoped Pointwise
theorem dilateBlock {r k : ℕ} {v t b η : ℝ} (hv : 0 < v) (hb : 1 < b) (he : 0 ≤ η)
    {A : Set (Times r)} (ma : MeasurableSet A) (p : ∀ x ∈ A, ∀ i, 0 ≤ x i)
    (short : ∀ x ∈ A, b*totalGap x < t-1)
    (spare : ∀ x ∈ A, η*(t-1) ≤ r*(t-1)-((r:ℝ)+k)*b*totalGap x) :
    exp ((b-1)/b*η)*together A k v t ≤ together (b • A) k v t := by
  have hp : 0 < b := by linarith
  have mb : MeasurableSet (b • A) := ma.const_smul₀ b
  have pb : ∀ x ∈ b • A, ∀ i, 0 ≤ x i := by
    rintro _ ⟨x,hx,rfl⟩ i
    exact mul_nonneg hp.le (p x hx i)
  obtain ⟨u,ui⟩ := togetherEq (k:=k) (v:=v) (t:=t) ma p
  obtain ⟨q,qi⟩ := togetherEq (k:=k) (v:=v) (t:=t) mb pb
  change together A k v t = ∫ x in A, continuation v t k x at u
  change together (b • A) k v t = ∫ x in b • A, continuation v t k x at q
  have scale := MeasureTheory.volume.setIntegral_comp_smul (continuation v t k) A hp.ne'
  rw [show Module.finrank ℝ (Times r) = r by simp [Times],abs_of_pos (by positivity),
      smul_eq_mul,←q] at scale
  rw [u,←integral_const_mul,←mul_inv_cancel_left₀ (pow_ne_zero r hp.ne') (together (b • A) k v t),
      ←scale,←integral_const_mul]
  have z : IntegrableOn (fun x : Times r => continuation v t k (b • x)) A := by
    have i : IntegrableOn (continuation v t k) (b • A) := qi
    apply (integrable_indicator_iff ma).mp
    refine (((integrable_indicator_iff mb).mpr i).comp_smul hp.ne').congr ?_
    refine ae_of_all _ fun x => ?_
    change (b • A).indicator (continuation v t k) (b • x) = _
    by_cases hx : x ∈ A
    · rw [Set.indicator_of_mem (show b • x ∈ b • A from ⟨x,hx,rfl⟩),Set.indicator_of_mem hx]
    · have na : b • x ∉ b • A := by rw [Set.mem_smul_set_iff_inv_smul_mem₀ hp.ne',inv_smul_smul₀ hp.ne'];exact hx
      rw [Set.indicator_of_notMem na,Set.indicator_of_notMem hx]
  exact setIntegral_mono_on (ui.const_mul _) (z.const_mul _) ma
    (fun x hx => moreMass hv hb he x (Finset.sum_nonneg fun i _ => p x hx i)
      (short x hx) (spare x hx))
end TripleCount
#print axioms TripleCount.dilateBlock
