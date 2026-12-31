import TangentLine
namespace Tangent
open Real MeasureTheory Set
noncomputable section

variable {v η : ℝ} {b : Wall} {V : ℝ → ℝ}

lemma pqBound {r x : ℝ} (hr : 2*η ≤ r) (hi : r ≤ 1) (he : 0 < η) (hx : 0 ≤ x) :
    P ((r+η)*x) * Q ((r-η)*x) ≤ exp 1 * (1+2*x)^2 * exp (2*η*x) := by
  have pm : 0 < r-η := by linarith
  have pp : 0 < r+η := by linarith
  apply (mul_le_mul_of_nonneg_left (qLe (mul_nonneg pm.le hx)) (pPos (by positivity)).le).trans
  unfold P
  rw [mul_mul_mul_comm,← exp_add,show (r+η)*x + (1-(r-η)*x) = 1+2*η*x by ring,exp_add]
  rw [show exp 1 * (1+2*x)^2 * exp (2*η*x) =
    ((1+2*x)*(1+2*x))*(exp 1 * exp (2*η*x)) by ring]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact mul_le_mul (by linarith [mul_le_mul_of_nonneg_right (show r+η ≤ 2 by linarith) hx]) (by linarith [mul_le_mul_of_nonneg_right (show r-η ≤ 2 by linarith) hx]) (by positivity) (by positivity)

def weight (d x : ℝ) := exp (-d*x)

theorem density (h : EndLaw v η V) (a : Barrier v η b)
    (t : ℝ) (n i : ℕ) (late : 2*max 0 (t-b 0) ≤ i*η) {x : ℝ} (hx : 0 ≤ x) :
    past b t i (b i+x) * suffix b V n i (b i+x) ≤
      touch b t V n i * (exp 1 * (1+2*x)^2 * exp (2*η*x)) := by
  obtain ⟨r,lo,hi,u,l,g⟩ := tangentRates a t i late
  have e := a.small
  have pp : 0 < r+η := by linarith
  have pm : 0 < r-η := by linarith
  have j := pastLine t pp i u l 0 x le_rfl hx
  have k := futureLine h pm (by linarith : r-η ≤ v-η) (n-i) i g 0 x le_rfl hx
  simp only [mul_zero,p0,q0,mul_one,add_zero] at j k
  have jn := (pastEnv b t h.up i).nn (b i)
  have kn := (suffixEnv b h n i).nn (b i+x)
  apply (mul_le_mul j k kn (mul_nonneg jn (pPos (by positivity)).le)).trans
  rw [mul_mul_mul_comm]
  exact mul_le_mul_of_nonneg_left (pqBound lo (hi.trans a.cap) e hx) (touchNN t h _ _)

lemma linearExp {d x : ℝ} (hd : 0 < d) (hx : 0 ≤ x) :
    1+2*x ≤ (1+4/d)*exp (d*x/2) := by
  have e := add_one_le_exp (d*x/2)
  apply le_trans _ (mul_le_mul_of_nonneg_left e (by positivity : (0:ℝ) ≤ 1+4/d))
  field_simp
  nlinarith [mul_nonneg (sq_nonneg d) hx]

def densityLoss (η : ℝ) := exp 1*(1+4/η)^2

lemma lossPos (η : ℝ) : 0 ≤ densityLoss η := mul_nonneg (exp_pos _).le (sq_nonneg _)

lemma absorbLinear {x : ℝ} (he : 0 < η) (hx : 0 ≤ x) :
    exp 1 * (1+2*x)^2 * exp (2*η*x) * weight (4*η) x ≤ densityLoss η * exp (-η*x) := by
  have z := pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ 1+2*x) (linearExp he hx) 2
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left z (exp_pos 1).le) (exp_pos _).le) (exp_pos _).le).trans_eq
  unfold densityLoss
  rw [mul_pow,← exp_nat_mul,← mul_assoc, mul_assoc _ (exp (_ * _)) (exp (2*η*x)),← exp_add,
    mul_assoc,← exp_add]
  norm_num
  ring_nf
  simp

theorem weightedDensity (h : EndLaw v η V) (a : Barrier v η b)
    (t : ℝ) (n i : ℕ) (late : 2*max 0 (t-b 0) ≤ i*η) {x : ℝ} (hx : 0 ≤ x) :
    past b t i (b i+x) * suffix b V n i (b i+x) * weight (4*η) x ≤
      touch b t V n i * densityLoss η * exp (-η*x) := by
  apply (mul_le_mul_of_nonneg_right (density h a t n i late hx) (exp_pos _).le).trans
  rw [mul_assoc,mul_assoc (touch ..)]
  exact mul_le_mul_of_nonneg_left (absorbLinear a.small hx) (touchNN t h _ _)
end
end Tangent
#print axioms Tangent.density
#print axioms Tangent.weightedDensity
