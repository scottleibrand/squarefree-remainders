import Stef
namespace TripleEntropy
open Real
noncomputable section

def entropy (p : ℝ) := -p*log p - (1-p)*log (1-p) + p * log 2
def penalty (p : ℝ) := log (2*(1-p)/p) / log (3/2)
def slope (h : ℝ) := log (1+2*exp (-(log (3/2))*h))

lemma cpos : 0 < log (3/2) := log_pos (by norm_num)

/-- The fractional power is admissible precisely on the part of the
curve where the proportion of changes runs from 2/3 down to 4/7. -/
theorem admissible {p : ℝ} (p0 : 0 < p) (p1 : p < 1) :
    penalty p ∈ Set.Icc (0:ℝ) 1 ↔ 4/7 ≤ p ∧ p ≤ 2/3 := by
  have a : 0 < 2*(1-p)/p := by have := sub_pos.mpr p1;positivity
  rw [Set.mem_Icc,penalty,le_div_iff₀ cpos,div_le_iff₀ cpos,zero_mul,one_mul,
    log_le_log_iff a (by norm_num : (0:ℝ)<3/2)]
  have l := log_le_log_iff (show (0:ℝ)<1 by norm_num) a
  rw [log_one] at l
  rw [l,le_div_iff₀ p0,div_le_iff₀ p0]
  constructor <;> rintro ⟨x,y⟩ <;> constructor <;> linarith

theorem exact_slope {p : ℝ} (p0 : 0 < p) (p1 : p < 1) :
    slope (penalty p) = -log (1-p) := by
  have a := sub_pos.mpr p1
  unfold slope penalty
  rw [neg_mul,mul_div_cancel₀ _ cpos.ne',exp_neg,exp_log (by positivity)]
  rw [show 1+2*(2*(1-p)/p)⁻¹=(1-p)⁻¹ by field_simp;ring,log_inv]

theorem curved {p : ℝ} (p0 : 0 < p) (p1 : p < 1) :
    slope (penalty p) + penalty p * log (3/2) * p = entropy p := by
  rw [exact_slope p0 p1,penalty,div_mul_cancel₀ _ cpos.ne',
    log_div (by have := sub_pos.mpr p1;positivity) p0.ne',
    log_mul (by norm_num) (sub_pos.mpr p1).ne',entropy]
  ring

/-- The entropy bound is sharp over all real tilts. -/
theorem optimal {p : ℝ} (p0 : 0 < p) (p1 : p < 1) (h : ℝ) :
    entropy p ≤ slope h + h * log (3/2) * p := by
  let x := 2*exp (-(log (3/2))*h)
  have xp : 0 < x := by unfold x;positivity
  have yp := sub_pos.mpr p1
  have a := log_le_sub_one_of_pos (show 0 < x/(1+x)/p by positivity)
  have b := log_le_sub_one_of_pos (show 0 < 1/(1+x)/(1-p) by positivity)
  rw [log_div (by positivity) p0.ne',log_div xp.ne' (by positivity)] at a
  rw [log_div (by positivity) yp.ne',log_div one_ne_zero (by positivity),log_one] at b
  have z : log x = log 2 + -(log (3/2))*h := by
    unfold x;rw [log_mul (by norm_num) (exp_pos _).ne',log_exp]
  rw [z] at a
  have c := mul_le_mul_of_nonneg_right a p0.le
  have d := mul_le_mul_of_nonneg_right b yp.le
  simp only [sub_mul,div_mul_cancel₀ _ p0.ne'] at c
  simp only [sub_mul,div_mul_cancel₀ _ yp.ne'] at d
  have e : x/(1+x) + 1/(1+x) = 1 := by field_simp;ring
  change entropy p ≤ log (1+x) + _
  unfold entropy
  linarith only [c,d,e]

theorem tail {p v : ℝ} (p0 : 0 < p) (p1 : p < 1) (hv : 0 < v)
    (edge : 1-p = exp (-(1/v))) (r t u : ℝ) (eq : r*entropy p=t) :
    (r+v*u)*slope (penalty p) + penalty p * log (3/2)*(p*r) = t+u := by
  have a := curved p0 p1
  have b := exact_slope p0 p1
  rw [edge,log_exp,neg_neg] at b
  have c : v*slope (penalty p) = 1 := by rw [b,mul_one_div,div_self hv.ne']
  linarith only [congrArg (fun x => r*x) a,congrArg (fun x => u*x) c,eq]

theorem exponent {v B k Q : ℝ} (balance : log 3 * B - 1 = log (3/2)*k)
    (root : Q = -log (3/2) * log v / log 3) :
    1-v+B*log v+k*Q = 1-v+log v/log 3 := by
  rw [root]
  have u := (log_pos (by norm_num : (1:ℝ)<3)).ne'
  field_simp
  linarith only [congrArg (fun x => log v*x) balance]
end
end TripleEntropy

#print axioms TripleEntropy.admissible
#print axioms TripleEntropy.exact_slope
#print axioms TripleEntropy.curved
#print axioms TripleEntropy.optimal
#print axioms TripleEntropy.tail
#print axioms TripleEntropy.exponent
