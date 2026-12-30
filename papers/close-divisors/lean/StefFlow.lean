import StefJump
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

namespace StefOrder
open Real Filter Topology Set

/-- Deterministic weight comparison at the join, including a possible early maximum. -/
theorem joinWeight (early later endpoint v δ : ℝ) (d : 0 ≤ δ)
    (hv : 0 ≤ v) (h : early ≤ later+v) :
    exp (-δ*v) * exp (-δ*(max 0 later + |endpoint|)) ≤
    exp (-δ*(max 0 (max early later) + |endpoint|)) := by
  rw [← exp_add, exp_le_exp]
  nlinarith [mul_le_mul_of_nonneg_left (join early later v hv h) d]

/-- The zero- and one-jump pieces suffice. n is exp(-bh) times the normalized
no-arrival test. z is the forward test at the shorter horizon. -/
theorem envelope {n z p h b e δ : ℝ} (eh : 0 ≤ e*h) (bn : 0 ≤ b*h*z)
    (pieces : exp (-(e*h))*n + b*h*exp (-(δ*h))*z ≤ p) :
    n ≤ exp (e*h)*p - b*h*exp (-(δ*h))*z := by
  have hn : 0 ≤ b*h*exp (-(δ*h))*z := by
    rw [mul_right_comm (b*h)]
    exact mul_nonneg bn (exp_pos _).le
  have l := mul_le_mul_of_nonneg_left pieces (exp_pos (e*h)).le
  rw [mul_add, ← mul_assoc, ← exp_add, add_neg_cancel,exp_zero,one_mul] at l
  linarith [mul_le_mul_of_nonneg_right (one_le_exp_iff.mpr eh) hn]

/-- A local slope bound for the discounted no-arrival term plus the
accumulated first-jump integral. No differentiability of either walk
expectation is assumed. -/
theorem localStep (B n z I : ℝ → ℝ) (V b p e δ j : ℝ)
    (v : 0 ≤ V)
    (hz : Tendsto z (𝓝[>] 0) (𝓝 1))
    (hi : Tendsto (fun h => I h / h) (𝓝[>] 0) (𝓝 j))
    (start : B 0 = (1+2/5*V)*p)
    (path : ∀ᶠ h in 𝓝[>] 0, B h = (1+2/5*V*exp (-3*h))*n h + I h)
    (bound : ∀ᶠ h in 𝓝[>] 0, n h ≤ exp (e*h)*p - b*h*exp (-(δ*h))*z h)
    (gen : -3*(2/5)*V*p + (1+2/5*V)*(e*p-b) + j ≤ 0) :
    ∀ r : ℝ, 0 < r → ∀ᶠ h in 𝓝[>] 0, (B h-B 0)/h < r := by
  let A : ℝ → ℝ := fun h => 1+2/5*V*exp (-3*h)
  have a : HasDerivAt A (-3*(2/5)*V) 0 := by
    unfold A
    convert (((hasDerivAt_id' (0:ℝ)).const_mul (-3)).exp.const_mul (2/5*V)).const_add 1 using 1
    simp; ring
  have d : HasDerivAt (fun h => A h * (exp (e*h)*p))
      (-3*(2/5)*V*p+(1+2/5*V)*(e*p)) 0 := by
    convert a.mul (((hasDerivAt_id' (0:ℝ)).const_mul e).exp.mul_const p) using 1
    simp [A]
  have d' := (hasDerivAt_iff_tendsto_slope_zero.mp d).mono_left
    (nhdsWithin_mono (0:ℝ) (show Ioi 0 ⊆ ({0}ᶜ : Set ℝ) from fun _ hy => ne_of_gt hy))
  simp only [zero_add, smul_eq_mul, mul_zero, exp_zero, one_mul] at d'
  have c : Tendsto (fun h => A h*b*exp (-(δ*h))) (𝓝[>] 0) (𝓝 ((1+2/5*V)*b)) := by
    have cc : Continuous (fun h : ℝ => A h*b*exp (-(δ*h))) := by unfold A; fun_prop
    simpa [A] using (cc.tendsto 0).mono_left (nhdsWithin_le_nhds (s:=Ioi 0))
  have total := (d'.sub (c.mul hz)).add hi
  intro r hr
  have lim := total.eventually (gt_mem_nhds (show
      -3*(2/5)*V*p+(1+2/5*V)*(e*p) - (1+2/5*V)*b*1 + j < r by linarith))
  filter_upwards [lim,path,bound,eventually_mem_nhdsWithin] with h l hp hb hh
  have pos : 0 < h := hh
  have an : 0 ≤ A h := by unfold A; positivity
  have az : A 0 = 1+2/5*V := by simp [A]
  rw [hp,start,← az]
  change (A h*n h + I h - A 0*p)/h < r
  apply lt_of_le_of_lt _ l
  calc
    _ ≤ (A h*(exp (e*h)*p-b*h*exp (-(δ*h))*z h) + I h - A 0*p)/h :=
      div_le_div_of_nonneg_right (by linarith [mul_le_mul_of_nonneg_left hb an]) pos.le
    _ = _ := by field_simp; ring
end StefOrder
namespace StefOrder
open Real Filter Topology Set

/-- Apply the first-arrival comparison to local bounds with arbitrary
positive normalization, which may depend on current time. -/
theorem integrateLocal {J : ℝ → ℝ} {s : ℝ} (hs : 0 ≤ s)
    (hc : ContinuousOn J (Icc 0 s))
    (loc : ∀ x ∈ Ico 0 s, ∃ (B : ℝ → ℝ) (k : ℝ), 0 < k ∧
      (∀ᶠ h in 𝓝[>] 0, J (x+h)-J x = k*(B h-B 0)) ∧
      (∀ r : ℝ, 0 < r → ∀ᶠ h in 𝓝[>] 0, (B h-B 0)/h < r)) :
    J s ≤ J 0 := by
  apply firstArrival hs hc
  intro x hx r hr
  obtain ⟨B,k,hk,hstep,hlim⟩ := loc x hx
  have add : Tendsto (fun h : ℝ => x+h) (𝓝[>] 0) (𝓝[>] x) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, ?_⟩
    · have hc1 : Continuous (fun h : ℝ => x+h) := by fun_prop
      simpa using (hc1.tendsto 0).mono_left
        (nhdsWithin_le_nhds (s:=Ioi 0))
    · filter_upwards [eventually_mem_nhdsWithin] with h hh
      exact lt_add_of_pos_right x hh
  intro hn
  obtain ⟨h,h0,h1,h2⟩ := ((add.eventually hn).and (hstep.and (hlim (r/k) (div_pos hr hk)))).exists
  apply h0
  rw [slope_def_field,h1,add_sub_cancel_left, mul_div_assoc,mul_comm k]
  exact (lt_div_iff₀ hk).mp h2
end StefOrder
#print axioms StefOrder.joinWeight
#print axioms StefOrder.envelope
#print axioms StefOrder.localStep
#print axioms StefOrder.integrateLocal
