import Comparison
import Volterra
import FourierCap
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

noncomputable section
open Real Set MeasureTheory
namespace PeakUpper

def harmonics (t u : ℝ) : Terms :=
  [(168/648,t),(168/648,u),(-24/648,2*t),(-24/648,2*u),
   (49/648,t+u),(49/648,t-u),(1/648,2*t+2*u),(1/648,2*t-2*u),
   (-7/648,2*t+u),(-7/648,2*t-u),(-7/648,t+2*u),(-7/648,t-2*u)]

def poly (l : Terms) (x : ℝ) :=
  1 + (l.map fun z => z.1*(cos (z.2*x)-1)).sum

theorem expand (t u x : ℝ) : kernel t u x ≤ poly (harmonics t u) x := by
  refine (FourierCap.pair (t*x) (u*x)).trans (le_of_eq ?_)
  simp only [FourierCap.P,poly,harmonics,List.map_cons,List.map_nil,List.sum_cons,
    List.sum_nil,add_mul,sub_mul,mul_assoc,cos_add,cos_sub,cos_two_mul]
  ring

lemma cosine_integral {a : ℝ} (ha : 0 < a) (w : ℝ) :
    (∫ x in Ioi (0:ℝ), exp (-a*x)*cos (w*x)) = a/(a^2+w^2) := by
  let c : ℂ := -↑a + ↑w * Complex.I
  have hn : c.re < 0 := by simp [c,ha]
  have e (x : ℝ) : exp (-a*x)*cos (w*x) = RCLike.re (Complex.exp (c*x)) := by
    rw [RCLike.re_to_complex,Complex.exp_re]
    simp [c]
  simp_rw [e]
  rw [integral_re (integrableOn_exp_mul_complex_Ioi hn 0),
    integral_exp_mul_complex_Ioi hn,RCLike.re_to_complex]
  simp [Complex.div_re,Complex.normSq_apply,c]
  ring

lemma poly_integral (l : Terms) {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun x => exp (-a*x)*poly l x) (Ioi 0) ∧
    (∫ x in Ioi (0:ℝ), exp (-a*x)*poly l x) = 1/a+excess l a := by
  have hi := integrableOn_exp_mul_Ioi (neg_lt_zero.mpr ha) 0
  have hv := integral_exp_mul_Ioi (neg_lt_zero.mpr ha) 0
  simp only [mul_zero,exp_zero,neg_div_neg_eq] at hv
  induction l with
  | nil => simpa [poly,excess] using And.intro hi hv
  | cons z l ih =>
    have hc : IntegrableOn (fun x => exp (-a*x)*cos (z.2*x)) (Ioi 0) := by
      refine hi.mono' (by fun_prop) ?_
      filter_upwards with x
      rw [Real.norm_eq_abs,abs_mul,abs_of_pos (exp_pos _)]
      exact mul_le_of_le_one_right (exp_pos _).le (abs_cos_le_one _)
    have he : (fun x => exp (-a*x)*poly (z::l) x) =
        fun x => exp (-a*x)*poly l x + z.1*(exp (-a*x)*cos (z.2*x)-exp (-a*x)) := by
      funext x
      simp only [poly,List.map_cons,List.sum_cons]
      ring
    rw [he]
    have hi' := (hc.sub hi).const_mul z.1
    simp only [Pi.sub_apply] at hi'
    refine ⟨ih.1.add hi',?_⟩
    rw [integral_add ih.1 hi',integral_const_mul,integral_sub hc hi,cosine_integral ha,hv,ih.2]
    simp only [excess,List.map_cons,List.sum_cons]
    ring

def L (t u a : ℝ) := ∫ x in Ioi (0:ℝ), exp (-a*x) * kernel t u x

theorem major (t u : ℝ) {a : ℝ} (ha : 0 < a) :
    L t u a ≤ 1/a+excess (harmonics t u) a := by
  obtain ⟨hi,he⟩ := poly_integral (harmonics t u) ha
  rw [← he]
  apply integral_mono_of_nonneg
  · filter_upwards with x
    unfold kernel
    positivity
  · exact hi
  · filter_upwards with x
    exact mul_le_mul_of_nonneg_left (expand t u x) (exp_pos _).le

#print axioms major
end PeakUpper
