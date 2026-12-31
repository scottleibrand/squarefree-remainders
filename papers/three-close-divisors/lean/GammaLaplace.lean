import GammaPeak
namespace Tangent
open Real Set MeasureTheory Filter
noncomputable section

def tent (a T x : ℝ) := exp (-a*|x-T|)

theorem tentArea {a : ℝ} (ha : 0 < a) (T : ℝ) :
    Integrable (tent a T) ∧ (∫ x, tent a T x) = 2/a := by
  have l : EqOn (fun x => exp (-a*T)*exp (a*x)) (tent a T) (Iic T) := by
    intro x hx
    simp only [tent,abs_of_nonpos (sub_nonpos.mpr (mem_Iic.mp hx)),← exp_add]
    congr 1;ring
  have r : EqOn (fun x => exp (a*T)*exp (-a*x)) (tent a T) (Ioi T) := by
    intro x hx
    simp only [tent,abs_of_nonneg (sub_nonneg.mpr (mem_Ioi.mp hx).le),← exp_add]
    congr 1;ring
  have i : Integrable (tent a T) := by
    rw [←integrableOn_univ,← union_compl_self (Iic T),compl_Iic,integrableOn_union]
    exact ⟨IntegrableOn.congr_fun ((integrableOn_exp_mul_Iic ha T).const_mul _) l measurableSet_Iic,
      IntegrableOn.congr_fun ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr ha) T).const_mul _) r measurableSet_Ioi⟩
  refine ⟨i,?_⟩
  rw [←integral_add_compl measurableSet_Iic i,compl_Iic,
    ←setIntegral_congr_fun measurableSet_Iic l,←setIntegral_congr_fun measurableSet_Ioi r,
    integral_const_mul,integral_const_mul,integral_exp_mul_Iic ha,
    integral_exp_mul_Ioi (neg_lt_zero.mpr ha)]
  rw [neg_mul,exp_neg]
  field_simp
  ring

theorem tentBound {a C : ℝ} (ha : 0 < a) (T x : ℝ) (hc : 0 ≤ C)
    {f : ℝ → ℝ} (nf : ∀ y > x, 0 ≤ f y) (u : ∀ y > x, f y ≤ C*tent a T y) :
    (∫ y in Ioi x, f y) ≤ C*(2/a) := by
  obtain ⟨i,e⟩ := tentArea ha T
  rw [←e,← integral_const_mul]
  have l := i.const_mul C
  refine (integral_mono_of_nonneg ((ae_restrict_mem measurableSet_Ioi).mono
    fun y hy => nf y hy) (l.integrableOn (s:=Ioi x))
    ((ae_restrict_mem measurableSet_Ioi).mono fun y hy => u y hy)).trans ?_
  exact setIntegral_le_integral l (Eventually.of_forall fun _ => mul_nonneg hc (exp_pos _).le)

end
end Tangent
#print axioms Tangent.tentBound
