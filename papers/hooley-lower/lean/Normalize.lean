import Uniqueness

noncomputable section
open MeasureTheory Set
namespace Peaks

lemma roof_row {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    (∫ y, roof 1 x y) = 6*(x-x^2) := by
  let a := min x (1-x)
  have ha : 0 ≤ a := le_min hx.1 (sub_nonneg.mpr hx.2)
  have hb : a ≤ 1 := (min_le_left _ _).trans hx.2
  have hc : 2*a ≤ 1 := by unfold a; rw [min_def]; split <;> linarith
  let t (y : ℝ) := max 0 (a-y)
  have E (y : ℝ) (hy : y ∈ Icc (0:ℝ) 1) :
      roof 1 x y = 6*(a - t y - t (1-y)) := by
    have e : min (min x y) (min (1-x) (1-y)) = min a (min y (1-y)) := by
      dsimp [a]; simp only [min_comm,min_left_comm,min_assoc]
    rw [roof,e,max_eq_right (le_min ha (le_min hy.1 (sub_nonneg.mpr hy.2)))]
    simp only [min_def,t,max_def]
    split_ifs <;> linarith
  have target : (∫ y, roof 1 x y) = ∫ y in Icc (0:ℝ) 1, roof 1 x y := by
    symm; apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro y hy
    by_cases h : 0 ≤ y
    · exact roof_eq_zero (Or.inr (Or.inr (Or.inr (le_of_not_ge fun a => hy ⟨h,a⟩))))
    · exact roof_eq_zero (Or.inr (Or.inl (le_of_not_ge h)))
  have ct : Continuous t := by dsimp [t]; fun_prop
  have st : Continuous (fun y => a-t y) := by fun_prop
  have rt : Continuous (fun y : ℝ => t (1-y)) := by fun_prop
  rw [target,setIntegral_congr_fun measurableSet_Icc E,integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub (st.intervalIntegrable _ _) (rt.intervalIntegrable _ _),
    intervalIntegral.integral_sub intervalIntegrable_const (ct.intervalIntegrable _ _),
    intervalIntegral.integral_comp_sub_left t,sub_zero,sub_self,intervalIntegral.integral_const,
    smul_eq_mul]
  have R : (∫ y in (0:ℝ)..1, t y) = a^2/2 := by
    simpa only [max_eq_right ha] using ramp hb
  rw [R]
  dsimp [a]
  rw [min_def]
  split <;> ring

lemma roof_mass : (∫ z : Pt, roof 1 z.1 z.2) = 1 := by
  rw [Measure.volume_eq_prod, integral_prod _ roof_board.integrable]
  have e : (∫ x, ∫ y, roof 1 x y) =
      ∫ x in Icc (0:ℝ) 1, ∫ y, roof 1 x y := by
    symm; apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    have g (y : ℝ) : roof 1 x y = 0 := by
      apply roof_eq_zero
      by_contra! h
      exact hx ⟨h.1.le,h.2.2.1.le⟩
    simp_rw [g,integral_zero]
  rw [e,setIntegral_congr_fun measurableSet_Icc (fun _ hx => roof_row hx),
    integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_sub
      ((show Continuous (fun x : ℝ => x) from continuous_id).intervalIntegrable _ _)
      ((by fun_prop : Continuous (fun x : ℝ => x^2)).intervalIntegrable _ _),
    integral_id,integral_pow]
  norm_num

theorem kernel_unique {f : ℝ → ℝ → ℝ} (hf : Board (fun z => f z.1 z.2))
    (he : fixed f) (hm : (∫ z : Pt, f z.1 z.2) = 1) : ∀ x y, f x y = roof 1 x y := by
  have k := unique_multiple hf he
  have e : f (1/2) (1/2)/3 = 1 := by
    conv_rhs => rw [← hm]
    conv_rhs => enter [2,z]; rw [k]
    rw [integral_const_mul,roof_mass,mul_one]
  intro x y
  rw [k,e,one_mul]

#print axioms kernel_unique
end Peaks
