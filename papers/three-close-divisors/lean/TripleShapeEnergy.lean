import TripleShapeProduct
namespace TripleCount.Shape
open Real AiryODE TripleEntropy
noncomputable section
variable {v H s x y : ℝ} {K i : ℕ}

def unit (x : ℝ) := (-AiryODE.z) * root3 (x^2/2)
def ceiling (v : ℝ) := 2*(128/centre v+1)
def allowance (v : ℝ) := 2879*unit (ceiling v)

lemma unitNN (x : ℝ) : 0 ≤ unit x :=
  mul_nonneg (neg_nonneg.mpr z_neg.le) (rtNN (by positivity))

lemma unitMono (hx : 0 ≤ x) (h : x ≤ y) : unit x ≤ unit y :=
  mul_le_mul_of_nonneg_left (rtMono (by positivity)
    (div_le_div_of_nonneg_right (pow_le_pow_left₀ hx h 2) (by norm_num))) (neg_nonneg.mpr z_neg.le)

lemma unitScale (a : ℝ) (p : 1 ≤ a) (x : ℝ) : unit (a*x) ≤ a*unit x := by
  have u : (a*x)^2/2 ≤ a^3 * (x^2/2) := by
    rw [mul_pow,pow_succ a 2]
    linarith only [mul_le_mul_of_nonneg_left p (sq_nonneg (a*x)),show (a*x)^2 = a^2*x^2 by ring]
  have scale : root3 (a^3*(x^2/2)) = a*root3 (x^2/2) := by
    rw [show a^3*(x^2/2) = (a * root3 (x^2/2))^3 by
      rw [mul_pow,root3_pow (by positivity)]]
    exact Real.pow_rpow_inv_natCast (mul_nonneg (by linarith) (rtNN (by positivity))) (by decide)
  unfold unit
  rw [mul_left_comm a,←scale]
  exact mul_le_mul_of_nonneg_left (rtMono (by positivity) u) (neg_nonneg.mpr z_neg.le)

lemma energyEq (s b : ℝ) : AiryODE.energy (s^2) b = unit (s*b) := by
  unfold unit AiryODE.energy;rw [mul_pow]

lemma curveEq (pc : 0 < centre v) (x : ℝ) :
    curvePrice v x = unit (slope x / (centre v*flatBend x)) := by
  rw [curvePrice,energyEq]
  congr 1
  have p := bendPos x
  change flatBend x * (1/(centre v * stop x * (stop x-1) * flatBend x^2)) =
    (1/(stop x * (stop x-1)))/(centre v*flatBend x)
  have a : 0 < stop x := by linarith [ends x]
  have b : 0 < stop x-1 := by linarith [ends x]
  field_simp

lemma unitComparison (ph : 1 ≤ H) (px : 0 ≤ x)
    (py : y ≤ ceiling v) (z : x ≤ inflate H * y) :
    unit x ≤ unit y + allowance v/H := by
  have f := factorBound ph
  have hi : 0 < H := by linarith
  have p : 0 ≤ y := nonneg_of_mul_nonneg_right (px.trans z) (by linarith [f.1])
  refine (unitMono px z).trans ((unitScale _ f.1 y).trans ?_)
  have a := mul_le_mul_of_nonneg_right f.2 (unitNN y)
  have b := mul_le_mul_of_nonneg_left (unitMono p py) (by positivity : 0 ≤ 2879/H)
  unfold allowance
  rw [show 2879*unit (ceiling v)/H = 2879/H*unit (ceiling v) by ring]
  linarith only [a,b]
end
end TripleCount.Shape
#print axioms TripleCount.Shape.unitComparison
