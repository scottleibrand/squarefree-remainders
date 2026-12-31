import BendUpper

/-! Move a positive starting height to zero. This comparison works for an
arbitrary bounded nonnegative continuation, without a monotonicity assumption. -/
noncomputable section
open Set Real MeasureTheory
namespace AiryODE.Bend
variable {s x z y : ℝ} {f : ℝ → ℝ} {m : ℕ}

def strip (s x : ℝ) := Icc (max 0 (x-s)) (max 0 (x-s)+s)

theorem strip_nn (h : y ∈ strip s x) : 0 ≤ y := (le_max_left _ _).trans h.1

theorem strip_volume (hs : 0 < s) (x : ℝ) : volume.real (strip s x) = s := by
  rw [strip,measureReal_def,Real.volume_Icc,add_sub_cancel_left,ENNReal.toReal_ofReal hs.le]

theorem transition_lower (hs : 0 < s) (h : y ∈ strip s x) (hz : 0 ≤ z) :
    exp (-1) * transition s x z ≤ transition s y z := by
  by_cases a : x ≤ z+s
  · have w : max 0 (x-s) ≤ z := max_le hz (by linarith)
    have l := (le_max_right _ _).trans h.1
    have b : y ≤ z+s := h.2.trans (by linarith)
    rw [transition,transition,ite_eq_left a,ite_eq_left b,pdf,pdf,
      mul_left_comm,← exp_add]
    refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (inv_nonneg.mpr hs.le)
    field_simp
    linarith
  rw [transition,ite_eq_right a,mul_zero]
  exact transition_nn hs _ _

theorem step_lower (hs : 0 < s) (hx : 0 ≤ x) (h : y ∈ strip s x)
    (hf : Reward f) : exp (-1) * step s 0 f x ≤ step s 0 f y := by
  rw [step_density hs hf.meas hx,step_density hs hf.meas (strip_nn h),← integral_const_mul]
  simp only [neg_zero,zero_mul,exp_zero,one_mul]
  have a : Integrable (fun z => transition s y z * f z) volume :=
    (integrable_of_integral_eq_one (transition_mass hs y)).mul_bdd hf.meas.aestronglyMeasurable
      (Filter.Eventually.of_forall hf.bound)
  refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun z =>
    mul_nonneg (exp_pos _).le (mul_nonneg (transition_nn hs _ _) (hf.nn z))) a.integrableOn ?_
  filter_upwards [ae_restrict_mem measurableSet_Ici] with z hz
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (transition_lower hs h hz) (hf.nn z)

def count (s x : ℝ) := ⌈((x+s)/s)^2⌉₊

theorem count_size (hs : 0 < s) (hx : 0 ≤ x) :
    0 < count s x ∧ (x+s)^2 ≤ (count s x:ℝ)*s^2 ∧
      scale (count s x) ≤ 4*((x+s)/s)^3 := by
  let t := (x+s)/s
  have a : 1 ≤ t := (one_le_div hs).mpr (by linarith)
  have b : 1 ≤ t^2 := by nlinarith
  have k : (count s x:ℝ) ≤ 2*t^2 :=
    (Nat.ceil_lt_add_one (sq_nonneg t)).le.trans (by linarith)
  refine ⟨Nat.ceil_pos.mpr (by positivity),?_,?_⟩
  · rw [← div_le_iff₀ (sq_pos_of_pos hs),← div_pow]
    exact Nat.le_ceil _
  apply le_of_sq_le_sq _ (by positivity)
  rw [scale_sq]
  exact (pow_le_pow_left₀ (Nat.cast_nonneg _) k 3).trans
    (show (2*t^2)^3 ≤ (4*t^3)^2 by nlinarith [pow_nonneg (by linarith : 0 ≤ t) 6])

theorem strip_lower (hs : 0 < s) (hx : 0 ≤ x) (h : y ∈ strip s x)
    {n : ℕ} (e : count s x = n+1) :
    floorCost s * ((x+s)/2) / (4*((x+s)/s)^3) ≤ entrance s n y := by
  obtain ⟨hp,h1,h2⟩ := count_size hs hx
  rw [e] at hp h1 h2
  have a := strip_nn h
  have b : y ≤ x+s := h.2.trans (add_le_add (max_le hx (by linarith)) le_rfl)
  have c : (x+s)/2 ≤ y+s := by linarith [(le_max_right _ _).trans h.1]
  have z := floorCost_pos hs
  exact (div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left c z.le)
    (scale_pos hp) h2).trans (entrance_lower hs le_rfl a n
      ((pow_le_pow_left₀ a b 2).trans h1))

#print axioms step_lower
#print axioms strip_lower
end AiryODE.Bend

namespace AiryODE.Bend
variable {s x : ℝ} {f : ℝ → ℝ} {m : ℕ}

theorem strip_gain (hs : 0 < s) (hx : 0 ≤ x) (hf : Reward f) :
    s * (floorCost s * ((x+s)/2) / (4*((x+s)/s)^3) * (exp (-1)*step s 0 f x)) ≤
      straight s (count s x) (step s 0 f) := by
  obtain ⟨n,e⟩ := Nat.exists_eq_succ_of_ne_zero (count_size hs hx).1.ne'
  have u := hf.step hs (le_refl (0:ℝ))
  rw [e,ballot hs u]
  have i : IntegrableOn (fun y => entrance s n y * step s 0 f y) (Ici 0) :=
    (entrance_int hs n).mul_bdd u.meas.aestronglyMeasurable
      (Filter.Eventually.of_forall u.bound)
  have nn : ∀ᵐ y ∂volume.restrict (Ici 0), 0 ≤ entrance s n y * step s 0 f y := by
    filter_upwards [ae_restrict_mem measurableSet_Ici] with y hy
    exact mul_nonneg (entrance_pos hs hy n).le (u.nn y)
  have sub : strip s x ⊆ Ici 0 := fun _ h => strip_nn h
  refine le_trans ?_ (setIntegral_mono_set i nn (Filter.Eventually.of_forall sub))
  have z := floorCost_pos hs
  conv_lhs => lhs;rw [← strip_volume hs x]
  rw [← smul_eq_mul,← setIntegral_const]
  refine setIntegral_mono_on (s := strip s x) (integrableOn_const measure_Icc_lt_top.ne)
    (i.mono_set sub) measurableSet_Icc ?_
  intro y hy
  exact mul_le_mul (strip_lower hs hx hy e) (step_lower hs hx hy hf)
    (mul_nonneg (exp_pos _).le (u.nn x)) (entrance_pos hs (strip_nn hy) n).le

def shiftCost (s x : ℝ) := 32 * exp 3 * ((x+s)/s)^2

theorem shift_pos (hs : 0 < s) (hx : 0 ≤ x) : 0 < shiftCost s x := by
  unfold shiftCost;positivity

theorem step_buffer (hs : 0 < s) (hx : 0 ≤ x) (hf : Reward f) :
    step s 0 f x ≤ shiftCost s x * straight s (count s x) (step s 0 f) := by
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
    (strip_gain hs hx hf) (shift_pos hs hx).le)
  unfold shiftCost floorCost
  rw [show exp 3 = exp 1 * exp 1 * exp 1 from by
    rw [← exp_add,← exp_add];norm_num,exp_neg]
  field_simp; ring

theorem Reward.repeat (hf : Reward f) (hs : 0 < s) (m : ℕ) :
    Reward ((Bend.step s 0)^[m] f) := by
  induction m with
  | zero => exact hf
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    exact ih.step hs le_rfl

theorem buffer (hs : 0 < s) (hx : 0 ≤ x) (hf : Reward f) (hm : 0 < m) :
    (step s 0)^[m] f x ≤ shiftCost s x * straight s (count s x + m) f := by
  cases m with
  | zero => contradiction
  | succ m =>
    rw [straight,Function.iterate_add_apply (step s 0) (count s x) (m+1),Function.iterate_succ_apply']
    exact step_buffer hs hx (hf.repeat hs m)

#print axioms strip_gain
#print axioms buffer
end AiryODE.Bend
