import Entropy
import StefMark
open Real MeasureTheory Set
namespace TripleEntropy
open intervalIntegral
noncomputable section

def kernel (v u : ℝ) := max 0 (v-1/u)/(1-exp (-u))
def area (v : ℝ) := ∫ u in (1:ℝ)..log 3, kernel v u
def equation (v : ℝ) := area v + log (3/2)*log v/log 3

lemma gp : 1 < log 3 := by linarith [log_three_gt_d9]
lemma gp0 : 0 < log 3 := by linarith [gp]

lemma den {u : ℝ} (h : 1 ≤ u) : 1/2 ≤ 1-exp (-u) := by
  rw [exp_neg]
  have l : 2 ≤ exp u := by linarith [add_one_le_exp u]
  have e : (exp u)⁻¹ ≤ 1/2 := by rw [← one_div];exact one_div_le_one_div_of_le (by norm_num) l
  linarith

lemma kc (v : ℝ) : ContinuousOn (kernel v) (Icc 1 (log 3)) := by
  unfold kernel
  apply ContinuousOn.div
  · have a : ContinuousOn (fun u => v-1/u) (Icc 1 (log 3)) := continuousOn_const.sub (continuousOn_const.div continuousOn_id
      fun x hx => ne_of_gt (lt_of_lt_of_le zero_lt_one hx.1))
    fun_prop
  · fun_prop
  · intro x hx
    exact ne_of_gt (by linarith [den hx.1])

lemma ki (v : ℝ) : IntervalIntegrable (kernel v) volume 1 (log 3) :=
  ContinuousOn.intervalIntegrable (by rw [uIcc_of_le gp.le];exact kc v)

lemma am : Monotone area := by
  intro v w e
  apply integral_mono_on gp.le (ki v) (ki w)
  intro u hu
  unfold kernel
  exact div_le_div_of_nonneg_right (max_le_max le_rfl (sub_le_sub e le_rfl))
    (by linarith [den hu.1])

lemma change (x y : ℝ) : area x - area y ≤ 2*|x-y| := by
  unfold area
  rw [← integral_sub (ki x) (ki y)]
  apply le_trans (b:=∫ _ in (1:ℝ)..log 3, 2*|x-y|) _
  · rw [intervalIntegral.integral_const,smul_eq_mul]
    exact mul_le_of_le_one_left (by positivity) (by linarith [log_three_lt_d9])
  · apply integral_mono_on gp.le ((ki x).sub (ki y)) intervalIntegrable_const
    intro u hu
    unfold kernel
    rw [← sub_div,div_le_iff₀ (by linarith [den hu.1] : 0 < 1-exp (-u))]
    have a : max 0 (x-1/u) ≤ max 0 (y-1/u)+|x-y| :=
      max_le (by linarith [le_max_left (0:ℝ) (y-1/u),abs_nonneg (x-y)])
        (by linarith [le_max_right (0:ℝ) (y-1/u),le_abs_self (x-y)])
    nlinarith [mul_le_mul_of_nonneg_left (den hu.1) (abs_nonneg (x-y))]

theorem unique_root : ∃! v : ℝ, v ∈ Ioo (1/log 3) 1 ∧ equation v=0 := by
  have l : 0 < 1/log 3 := by have := gp0; positivity
  have r : 1/log 3 < 1 := by rw [div_lt_iff₀ gp0];linarith [gp]
  have a : area (1/log 3) = 0 := by
    unfold area
    have e : EqOn (kernel (1/log 3)) (fun _ => (0:ℝ)) (uIcc 1 (log 3)) := by
      rw [uIcc_of_le gp.le]
      intro u hu
      have w := one_div_le_one_div_of_le (lt_of_lt_of_le zero_lt_one hu.1) hu.2
      simp only [kernel,zero_div,max_eq_left (sub_nonpos.mpr w)]
    rw [integral_congr e];simp
  have b : 0 < area 1 := by
    apply integral_pos gp (kc 1)
    · intro u hu
      exact div_nonneg (le_max_left _ _) (by linarith [den hu.1.le])
    · exact ⟨log 3,⟨gp.le,le_rfl⟩,div_pos (lt_max_of_lt_right (by linarith))
        (by linarith [den gp.le])⟩
  have ac : LipschitzWith 2 area := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [Real.dist_eq,Real.dist_eq,abs_le]
    norm_num
    constructor
    · have t := change y x
      rw [abs_sub_comm] at t
      linarith
    · linarith [change x y]
  have ec : ContinuousOn equation (Icc (1/log 3) 1) :=
    ac.continuous.continuousOn.add ((continuousOn_const.mul
      (continuousOn_id.log fun v hv => ne_of_gt (l.trans_le hv.1))).div_const _)
  have lo : equation (1/log 3) < 0 := by
    rw [equation,a,zero_add]
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg cpos (log_neg l r)) gp0
  have hi : 0 < equation 1 := by simpa [equation] using b
  obtain ⟨v,hv,e⟩ := intermediate_value_Icc r.le ec (show (0:ℝ) ∈ _ from ⟨lo.le,hi.le⟩)
  have inc : StrictMonoOn equation (Icc (1/log 3) 1) := by
    intro x hx y _ h
    exact add_lt_add_of_le_of_lt (am h.le)
      (div_lt_div_of_pos_right (mul_lt_mul_of_pos_left (log_lt_log (l.trans_le hx.1) h) cpos) gp0)
  refine ⟨v,⟨⟨hv.1.lt_of_ne ?_,hv.2.lt_of_ne ?_⟩,e⟩,?_⟩
  · intro h;rw [← h] at e;linarith
  · intro h;rw [h] at e;linarith
  · rintro w ⟨h,t⟩
    exact inc.injOn (Ioo_subset_Icc_self h) hv (t.trans e.symm)

end
end TripleEntropy
#print axioms TripleEntropy.unique_root

namespace TripleEntropy
open intervalIntegral
noncomputable section

lemma area_bounds {v : ℝ} (vl : 981/1000 ≤ v) (vh : v ≤ 1) :
    3/5*(log 3-1/v)^2 ≤ area v ∧ area v ≤ (log 3-1/v)^2 := by
  have vp : 0 < v := by linarith
  let a := 1/v
  have al : 1 ≤ a := (le_div_iff₀ vp).mpr (by linarith)
  have ah : a ≤ log 3 := (div_le_iff₀ vp).mpr (by nlinarith [log_three_gt_d9])
  have sub (x y : ℝ) (l : 1 ≤ x) (r : y ≤ log 3) (e : x ≤ y) :
      IntervalIntegrable (kernel v) volume x y := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le e]
    exact (kc v).mono (Icc_subset_Icc l r)
  have z : (∫ u in (1:ℝ)..a, kernel v u) = 0 := by
    have e : EqOn (kernel v) (fun _ => (0:ℝ)) (uIcc 1 a) := by
      rw [uIcc_of_le al]
      intro u hu
      have w : v ≤ 1/u := (le_div_iff₀ (by linarith [hu.1] : 0<u)).mpr (by
        rw [mul_comm];exact (le_div_iff₀ vp).mp hu.2)
      simp only [kernel,max_eq_left (sub_nonpos.mpr w),zero_div]
    rw [integral_congr e];simp
  have cmp (u) (h : u ∈ Icc a (log 3)) :
      6/5*(u-a) ≤ kernel v u ∧ kernel v u ≤ 2*(u-a) := by
    have u1 := al.trans h.1
    have up := zero_lt_one.trans_le u1
    have x : v*(u-a) = (v-1/u)*u := by unfold a;field_simp
    have y : 0 ≤ v-1/u := by
      apply nonneg_of_mul_nonneg_left _ up
      rw [← x];exact mul_nonneg vp.le (sub_nonneg.mpr h.1)
    have d := den u1
    have w : 1-exp (-u) ≤ 2/3 := by
      have e := exp_le_exp.mpr h.2
      rw [exp_log (by norm_num : (0:ℝ)<3)] at e
      rw [exp_neg]
      have r := one_div_le_one_div_of_le (exp_pos u) e
      rw [one_div (exp u)] at r;linarith
    have b : 6/5 * ((1-exp (-u))*u) ≤ v := by
      nlinarith [mul_le_mul_of_nonneg_right w up.le,h.2,log_three_lt_d9]
    have c : v ≤ 2*((1-exp (-u))*u) := by nlinarith
    rw [kernel,max_eq_right y,le_div_iff₀ (by linarith : 0<1-exp (-u)),div_le_iff₀ (by linarith : 0<1-exp (-u))]
    constructor
    · apply le_of_mul_le_mul_right _ up
      linarith only [x,mul_le_mul_of_nonneg_right b (sub_nonneg.mpr h.1)]
    · apply le_of_mul_le_mul_right _ up
      linarith only [x,mul_le_mul_of_nonneg_right c (sub_nonneg.mpr h.1)]
  have integ (b : ℝ) : IntervalIntegrable (fun u => b*(u-a)) volume a (log 3) :=
    (by fun_prop : Continuous (fun u : ℝ => b*(u-a))).intervalIntegrable _ _
  have val (b : ℝ) : (∫ u in a..log 3, b*(u-a)) = b/2*(log 3-a)^2 := by
    rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_sub (f:=fun x : ℝ => x) (g:=fun _ => a)
      (continuous_id.intervalIntegrable _ _) intervalIntegrable_const,integral_id,
      intervalIntegral.integral_const,smul_eq_mul];ring
  have r := sub a _ al le_rfl ah
  have l := integral_mono_on ah (integ (6/5)) r (fun u hu => (cmp u hu).1)
  have t := integral_mono_on ah r (integ 2) (fun u hu => (cmp u hu).2)
  rw [val] at l t
  rw [area,← integral_add_adjacent_intervals (sub _ _ le_rfl ah al) r,z,zero_add]
  change 3/5*(log 3-a)^2 ≤ _ ∧ _ ≤ (log 3-a)^2
  constructor <;> linarith

end
end TripleEntropy
#print axioms TripleEntropy.area_bounds

namespace TripleEntropy
noncomputable section

theorem bracket {v : ℝ} (hv : 0 < v) (e : equation v=0) :
    981/1000 < v ∧ v < 99/100 := by
  have low := (area_bounds (v:=981/1000) le_rfl (by norm_num)).2
  have high := (area_bounds (v:=99/100) (by norm_num) (by norm_num)).1
  have cl : 405/1000 < log (3/2) := by
    rw [log_div (by norm_num) (by norm_num)];linarith [log_three_gt_d9,log_two_lt_d9]
  have ch : log (3/2) < 406/1000 := by
    rw [log_div (by norm_num) (by norm_num)];linarith [log_three_lt_d9,log_two_gt_d9]
  rw [equation,← eq_neg_iff_add_eq_zero,← neg_div,eq_div_iff gp0.ne'] at e
  constructor
  · by_contra! h
    have a : area v ≤ 65/10000 := by
      apply (am h).trans
      apply low.trans
      nlinarith [log_three_gt_d9,log_three_lt_d9]
    have u := log_le_sub_one_of_pos hv
    have b := mul_le_mul a (show log 3 ≤ 11/10 by linarith [log_three_lt_d9]) gp0.le (by norm_num)
    nlinarith
  · by_contra! h
    have a : 46/10000 ≤ area v := by
      apply le_trans _ (am h)
      apply le_trans _ high
      nlinarith [log_three_gt_d9]
    have u := log_le_sub_one_of_pos (inv_pos.mpr hv)
    rw [log_inv] at u
    have t : v⁻¹ ≤ 100/99 := by rw [← one_div,div_le_iff₀ hv];linarith
    have b := mul_le_mul a (show 1 ≤ log 3 from gp.le) zero_le_one (by linarith)
    nlinarith [mul_le_mul_of_nonneg_left (show -log v ≤ 1/99 by linarith) cpos.le]

theorem slack {v : ℝ} (hv : 0 < v) (e : equation v=0) :
    v-1/log 3+3*(-log v/log 3) < 1/8 ∧ log 3-1/v < 9/100 := by
  obtain ⟨vl,vh⟩ := bracket hv e
  have u := log_le_sub_one_of_pos (inv_pos.mpr hv)
  rw [log_inv] at u
  have b : -log v ≤ (1000/981)*(1-v) := by
    have m : v⁻¹ ≤ 1000/981 := by rw [← one_div,div_le_iff₀ hv];linarith
    nlinarith [mul_le_mul_of_nonneg_right m (by linarith : 0 ≤ 1-v),inv_mul_cancel₀ hv.ne']
  constructor
  · have g := gp0
    field_simp
    nlinarith [mul_le_mul_of_nonneg_right log_three_lt_d9.le (by linarith : 0 ≤ 8*v-1)]
  · have l : 100/99 ≤ 1/v := (le_div_iff₀ hv).mpr (by linarith)
    linarith [log_three_lt_d9]
end
end TripleEntropy
#print axioms TripleEntropy.slack

namespace TripleEntropy
noncomputable section
theorem join_range {v : ℝ} (hv : 0 < v) (e : equation v=0) :
    3/2 < 1/(1-exp (-(1/v))) ∧ 1/(1-exp (-(1/v))) < 159/100 := by
  obtain ⟨vl,vh⟩ := bracket hv e
  have a : 1 < 1/v := (lt_div_iff₀ hv).mpr (by linarith)
  have b : 1/v < log 3 := (div_lt_iff₀ hv).mpr (by nlinarith [log_three_gt_d9])
  have h := exp_lt_exp.mpr b
  rw [exp_log (by norm_num : (0:ℝ)<3)] at h
  have k := exp_one_gt_d9.trans (exp_lt_exp.mpr a)
  have l : 1/3 < exp (-(1/v)) := by
    rw [exp_neg,← one_div (exp _),div_lt_div_iff₀ (by norm_num) (exp_pos _)]
    linarith
  have u : exp (-(1/v)) < 37/100 := by
    rw [exp_neg,← one_div (exp _),div_lt_iff₀ (exp_pos _)]
    linarith
  have d : 0 < 1-exp (-(1/v)) := by linarith
  rw [lt_div_iff₀ d,div_lt_iff₀ d]
  constructor <;> linarith
end
end TripleEntropy
#print axioms TripleEntropy.join_range
