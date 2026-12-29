import Pair

/-! A local invariant for *simultaneous* percentage changes in prices.
No Abel sum or interchange of derivatives and integrals is needed.
The constants are chosen to keep the induction slack. -/
namespace Ties
open Real Set
noncomputable section

def response (U X z : ℝ) := entropy z * U + gate z * X

lemma response_deriv (U X z : ℝ) :
    HasDerivAt (response U X) (gate z*(1-gate z)*(X-z*U)) z := by
  have h := (((lg_deriv z).sub ((hasDerivAt_id' z).mul (gate_deriv z))).mul_const U).add
    ((gate_deriv z).mul_const X)
  convert h using 1
  · rfl
  ring

lemma band_abs {x : ℝ} (h : x ∈ band) : |x| ≤ 1 := by
  rw [abs_le]
  constructor <;> linarith [h.1,h.2,log_two_lt_d9]

lemma bound_response {t U X z : ℝ} (hu : |U| ≤ t) (hx : |X| ≤ 3*t) (hz : z ∈ band) :
    |gate z*(1-gate z)*(X-z*U)| ≤ t := by
  have ht := (abs_nonneg _).trans hu
  obtain ⟨lo,hi⟩ := gate_limits hz
  have q : |gate z*(1-gate z)| ≤ 1/4 := by
    rw [abs_of_nonneg (mul_nonneg (by linarith) (by linarith))]
    nlinarith [sq_nonneg (gate z-1/2)]
  have b : |z*U| ≤ t := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right (band_abs hz) (abs_nonneg _)).trans (by linarith)
  have a : |X-z*U| ≤ 4*t := (abs_sub _ _).trans (by linarith)
  rw [abs_mul]
  exact (mul_le_mul q a (abs_nonneg _) (by norm_num)).trans (by linarith)

theorem response_short {t U X x y : ℝ} (hu : |U| ≤ t) (hx : |X| ≤ 3*t)
    (h₁ : x ∈ band) (h₂ : y ∈ band) (h : x ≤ y) :
    |response U X x - response U X y| ≤ t*(y-x) := by
  let f (z : ℝ) := t*z
  have d (z : ℝ) : HasDerivAt f t z := by
    simpa using (hasDerivAt_id' z).const_mul t
  have hm : MonotoneOn (f + response U X) band := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
      (fun z _ => ((d z).add (response_deriv U X z)).continuousAt.continuousWithinAt)
      (fun z _ => ((d z).add (response_deriv U X z)).hasDerivWithinAt)
    intro z hz
    linarith [(abs_le.mp (bound_response hu hx (show z ∈ band from interior_subset hz))).1]
  have hn : MonotoneOn (f - response U X) band := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
      (fun z _ => ((d z).sub (response_deriv U X z)).continuousAt.continuousWithinAt)
      (fun z _ => ((d z).sub (response_deriv U X z)).hasDerivWithinAt)
    intro z hz
    linarith [(abs_le.mp (bound_response hu hx (show z ∈ band from interior_subset hz))).2]
  have a := hm h₁ h₂ h
  have b := hn h₁ h₂ h
  simp only [Pi.add_apply,Pi.sub_apply,f] at a b
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem propagate {p t U X C x c : ℝ} (ht : 0 < t)
    (hu : |U| ≤ t) (hx : |X| ≤ 3*t) (hc : |C| ≤ 3*p)
    (h₁ : (x+c)/t ∈ band) (h₂ : x/t ∈ band)
    (neg : c ≤ 0) (low : -p ≤ c) :
    |response U (X+C) ((x+c)/t) - response U X (x/t)| ≤ 3*p := by
  have hs := response_short hu hx h₁ h₂
    ((div_le_div_iff_of_pos_right ht).mpr (by linarith))
  have eq : t*(x/t - (x+c)/t) = -c := by field_simp; ring
  rw [eq] at hs
  obtain ⟨lo,hi⟩ := gate_limits h₁
  have e : |gate ((x+c)/t) * C| ≤ 1/2 * (3*p) := by
    rw [abs_mul,abs_of_nonneg (show 0 ≤ gate ((x+c)/t) from by linarith)]
    exact mul_le_mul hi hc (abs_nonneg _) (by norm_num)
  rw [show response U (X+C) ((x+c)/t) - response U X (x/t) =
    (response U X ((x+c)/t) - response U X (x/t)) + gate ((x+c)/t)*C by
    unfold response; ring]
  apply (abs_add_le _ _).trans
  linarith

lemma entropy_interval {x : ℝ} (h : x ∈ band) : 0 ≤ entropy x ∧ entropy x ≤ log 3 := by
  have a : (0:ℝ) ∈ band := ⟨by linarith [log_two_gt_d9], by linarith [log_two_gt_d9]⟩
  have b := curvature h a
  have z : lg 0 = log 3 := by norm_num [lg]
  rw [z] at b
  obtain ⟨lo,hi⟩ := gate_limits h
  have hx := (abs_le.mp (band_abs h)).2
  have hm : log 2 ≤ lg x := log_le_log (by norm_num) (le_add_of_nonneg_right (exp_pos x).le)
  refine ⟨?_,by nlinarith⟩
  unfold entropy
  nlinarith [log_two_gt_d9]

theorem propagate_birth {t U X x : ℝ} (hu : |U| ≤ t) (hx : |X| ≤ t)
    (h : x ∈ band) : |response U X x - 2*log 2*U| ≤ 3*t := by
  obtain ⟨l,u⟩ := entropy_interval h
  obtain ⟨lo,hi⟩ := gate_limits h
  have a : |entropy x - 2*log 2| ≤ 2 :=
    abs_le.mpr ⟨by linarith [log_two_lt_d9],by linarith [log_three_lt_d9,log_two_gt_d9]⟩
  have b : |gate x| ≤ 1 := abs_le.mpr ⟨by linarith,by linarith⟩
  rw [show response U X x - 2*log 2*U =
    (entropy x - 2*log 2)*U + gate x*X by unfold response; ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul]
  linarith [mul_le_mul a hu (abs_nonneg _) (by norm_num),
    mul_le_mul b hx (abs_nonneg _) (by norm_num)]

#print axioms propagate
#print axioms propagate_birth
end
end Ties
