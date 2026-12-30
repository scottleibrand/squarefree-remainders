import Decay
open Real MeasureTheory Set
noncomputable section
namespace PeakUpper

def sectionMass (t : ℝ) := ∫ u in Ioo 0 t, cap (t,u)

lemma cap_ct : Continuous cap := by
  unfold cap penalty harmonics
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,div_one]
  fun_prop (disch := intros; positivity)

lemma cap_nn (p : ℝ × ℝ) : 0 ≤ cap p := le_min zero_le_one (exp_pos _).le

lemma section_nn (t : ℝ) : 0 ≤ sectionMass t := integral_nonneg fun _ => cap_nn _

def radial (t : ℝ) := (1.39*(5/4*9+2*(81/56)))*t^((-11:ℝ)/9)

lemma inner_bound {t : ℝ} (ht : 0 < t) : sectionMass t ≤ radial t := by
  have h1 : IntervalIntegrable (left t) volume 0 t :=
    (intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1:ℝ)< -8/9)).const_mul _
  have h2 : IntervalIntegrable (right t) volume 0 t := by
    have h := (intervalIntegral.intervalIntegrable_rpow' (a:=t) (b:=0)
      (by norm_num : (-1:ℝ)< -25/81)).comp_sub_left t
    rw [sub_self,sub_zero] at h
    exact h.const_mul _
  unfold sectionMass
  rw [← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le ht.le]
  refine (intervalIntegral.integral_mono_on_of_le_Ioo ht.le
    ((cap_ct.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)
    (h1.add h2) (fun u hu => split hu.1 hu.2)).trans ?_
  rw [intervalIntegral.integral_add h1 h2]
  unfold left right radial
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_sub_left (fun x => x^((-25:ℝ)/81)),
    sub_self,sub_zero,integral_rpow (Or.inl (by norm_num)),integral_rpow (Or.inl (by norm_num)),
    zero_rpow (by norm_num : (-8:ℝ)/9+1 ≠ 0),zero_rpow (by norm_num : (-25:ℝ)/81+1 ≠ 0)]
  have l := (rpow_add ht ((-4:ℝ)/3) (-8/9+1)).symm
  have r := (rpow_add ht ((-155:ℝ)/81) (-25/81+1)).symm
  rw [show (-4:ℝ)/3+(-8/9+1) = -11/9 by norm_num] at l
  rw [show (-155:ℝ)/81+(-25/81+1) = -11/9 by norm_num] at r
  apply le_of_eq
  calc
    _ = 1.39*(5/4)*9*(t^((-4:ℝ)/3)*t^((-8:ℝ)/9+1)) + 1.39*2*(81/56)*(t^((-155:ℝ)/81)*t^((-25:ℝ)/81+1)) := by ring
    _ = _ := by rw [l,r]; ring

def cutoff : ℝ := 2^45

lemma tail_price : IntegrableOn radial (Ioi cutoff) ∧
    (∫ t in Ioi cutoff, radial t) ≤ 9/100 := by
  have hc : 0 < cutoff := by unfold cutoff; positivity
  have hp : (-11:ℝ)/9 < -1 := by norm_num
  refine ⟨(integrableOn_Ioi_rpow_of_lt hp hc).const_mul _,?_⟩
  unfold radial
  rw [integral_const_mul,integral_Ioi_rpow_of_lt hp hc]
  unfold cutoff
  rw [← rpow_natCast_mul (by norm_num),show (↑(45:ℕ):ℝ)*(-11/9+1) = -↑(10:ℕ) by norm_num,
    rpow_neg (by norm_num : (0:ℝ) ≤ 2), rpow_natCast]
  norm_num

#print axioms inner_bound
#print axioms tail_price
end PeakUpper
