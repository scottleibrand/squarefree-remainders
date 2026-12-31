import NoGap
open MeasureTheory Real
namespace NoGap
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

-- Two exponential tangents replace Jensen under a normalized tilted law.
theorem tangent (y q k : ℝ) (hk : 0 ≤ k) :
    exp (-k*q) * ((1+k) - k * exp (y-q)) ≤ exp (-k*y) := by
  have a : (1+k) - k * exp (y-q) ≤ exp (-k*(y-q)) := by
    linarith [mul_le_mul_of_nonneg_left (add_one_le_exp (y-q)) hk,
      add_one_le_exp (-k*(y-q))]
  refine (mul_le_mul_of_nonneg_left a (exp_pos _).le).trans ?_
  rw [← exp_add, show -k*q + -k*(y-q) = -k*y by ring]

-- f and g include the same nonnegative vector times old and new tests.
theorem switchTest {f g Y : X → ℝ} {M q k : ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ)
    (hy : Integrable (fun x => exp (Y x)*f x) μ)
    (hn : ∀ᵐ x ∂μ, 0 ≤ f x) (hk : 0 ≤ k)
    (tail : (∫ x, exp (Y x)*f x ∂μ) ≤ M)
    (ratio : ∀ᵐ x ∂μ, exp (-k*Y x) * f x ≤ g x)
    (start : M * exp (-q) ≤ ∫ x, f x ∂μ) :
    M * exp (-((1+k)*q)) ≤ ∫ x, g x ∂μ := by
  have hi : Integrable (fun x => (1+k)*f x - (k*exp (-q))*(exp (Y x)*f x)) μ :=
    (hf.const_mul _).sub (hy.const_mul _)
  have h : (∫ x, exp (-k*q)*((1+k)*f x - (k*exp (-q))*(exp (Y x)*f x)) ∂μ)
      ≤ ∫ x, g x ∂μ := by
    apply integral_mono_ae (hi.const_mul _) hg
    filter_upwards [hn, ratio] with x nx rx
    refine le_trans ?_ ((mul_le_mul_of_nonneg_right (tangent (Y x) q k hk) nx).trans rx)
    change exp _ * (_ - _ * (_ * _)) ≤ _
    rw [sub_eq_add_neg (Y x), exp_add]
    exact le_of_eq (by ring)
  rw [integral_const_mul, integral_sub (hf.const_mul _) (hy.const_mul _),
    integral_const_mul, integral_const_mul] at h
  refine le_trans ?_ h
  rw [show -((1+k)*q) = -k*q + -q by ring, exp_add, ← mul_assoc, mul_comm M,
    mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  linarith [mul_le_mul_of_nonneg_left start (show 0 ≤ 1+k by linarith),
    mul_le_mul_of_nonneg_left tail (mul_nonneg hk (exp_pos (-q)).le)]

#print axioms tangent
#print axioms switchTest

-- t increments are twice the allowed fractional adjoint errors.
structure Segment (μ : Measure X) (m : ℕ) (p v t : ℕ → ℝ) (M Q : ℝ) where
  f : ℕ → X → ℝ
  g : ℕ → X → ℝ
  Y : ℕ → X → ℝ
  old : ∀ i < m, Integrable (f i) μ
  newTest : ∀ i < m, Integrable (g i) μ
  weighted : ∀ i < m, Integrable (fun x => exp (Y i x)*f i x) μ
  positive : ∀ i < m, ∀ᵐ x ∂μ, 0 ≤ f i x
  mass : ∀ i < m, p i = ∫ x, f i x ∂μ
  moment : ∀ i < m, (∫ x, exp (Y i x)*f i x ∂μ) ≤ M
  ratio : ∀ i < m, ∀ᵐ x ∂μ, exp (-(v (i+1)-v i)*Y i x) * f i x ≤ g i x
  adjoint : ∀ i < m, (∫ x, g i x ∂μ) - M * exp (-Q) * ((t (i+1)-t i)/2) ≤ p (i+1)
  v0 : v 0 = 0
  t0 : t 0 = 0
  vm : Monotone v
  tm : Monotone t
  cost : ∀ i < m, t (i+1)-t i ≤ 1

theorem pay {M Q z w δ p g : ℝ} (hm : 0 ≤ M) (hd : 0 ≤ δ) (hs : δ ≤ 1/2)
    (hQ : z ≤ Q) (hw : z+2*δ ≤ w)
    (hg : M * exp (-z) ≤ g) (hp : g - M * exp (-Q) * δ ≤ p) :
    M * exp (-w) ≤ p := by
  have a := mul_le_mul_of_nonneg_left (exp_le_exp.mpr (neg_le_neg hw)) hm
  rw [neg_add, exp_add, ← mul_assoc, ← neg_mul] at a
  have b := mul_le_mul_of_nonneg_left (retain hd hs) (mul_nonneg hm (exp_pos (-z)).le)
  have c := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (neg_le_neg hQ)) hm) hd
  linarith

theorem inside {p v t : ℕ → ℝ} {m : ℕ} {B M Q : ℝ}
    (s : Segment μ m p v t M Q) (hb : 0 ≤ B) (hm : 0 ≤ M)
    (start : M * exp (-B) ≤ p 0)
    (cap : exp (v m)*(B+t m) ≤ Q) :
    ∀ i ≤ m, M * exp (-(exp (v i)*(B+t i))) ≤ p i := by
  intro i hi
  induction i with
  | zero => simpa [s.v0,s.t0] using start
  | succ i ih =>
    have h : i < m := hi
    have dv := sub_nonneg.mpr (s.vm (Nat.le_succ i))
    have dt := sub_nonneg.mpr (s.tm (Nat.le_succ i))
    have vt : 0 ≤ t i := s.t0 ▸ s.tm (Nat.zero_le i)
    have vv : 0 ≤ v (i+1) := s.v0 ▸ s.vm (Nat.zero_le (i+1))
    have r := ih h.le
    rw [s.mass i h] at r
    have a := switchTest (s.old i h) (s.newTest i h) (s.weighted i h) (s.positive i h)
      dv (s.moment i h) (s.ratio i h) r
    have b := mul_le_mul_of_nonneg_right
      (show 1+(v (i+1)-v i) ≤ exp (v (i+1)-v i) by
        rw [add_comm]; exact add_one_le_exp _)
      (mul_nonneg (exp_pos (v i)).le (add_nonneg hb vt))
    rw [← mul_assoc (exp _) (exp _), ← exp_add, sub_add_cancel] at b
    have d := mul_le_mul_of_nonneg_right (one_le_exp_iff.mpr vv) dt
    refine pay hm (div_nonneg dt (by norm_num)) (by linarith [s.cost i h]) ?_ ?_ a (s.adjoint i h)
    · exact b.trans ((mul_le_mul (exp_le_exp.mpr (s.vm hi))
        (add_le_add_right (s.tm h.le) _) (add_nonneg hb vt) (exp_pos _).le).trans cap)
    · linarith

#print axioms pay
#print axioms inside

theorem segmentLoss {p v t : ℕ → ℝ} {m : ℕ} {B M Q : ℝ}
    (s : Segment μ m p v t M Q) (hb : 0 ≤ B) (hm : 0 ≤ M)
    (start : M * exp (-B) ≤ p 0)
    (cap : exp (v m)*(B+t m) ≤ Q) :
    exp (B - exp (v m)*(B+t m)) * p 0 ≤ p m := by
  have le : M ≤ p 0 * exp B := by
    have a := mul_le_mul_of_nonneg_right start (exp_pos B).le
    rwa [mul_assoc, ← exp_add, neg_add_cancel, exp_zero, mul_one] at a
  let s' : Segment μ m p v t (p 0 * exp B) Q :=
    { s with
      moment := fun i h => (s.moment i h).trans le
      adjoint := fun i h => by
        have d := div_nonneg (sub_nonneg.mpr (s.tm (Nat.le_succ i))) (show (0:ℝ) ≤ 2 by norm_num)
        exact le_trans (sub_le_sub_left
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right le (exp_pos _).le) d) _)
          (s.adjoint i h) }
  have a := inside s' hb (hm.trans le) (by rw [mul_assoc, ← exp_add, add_neg_cancel,
    exp_zero, mul_one]) cap m le_rfl
  rw [mul_assoc, ← exp_add, mul_comm] at a
  rwa [sub_eq_add_neg]

#print axioms segmentLoss
end NoGap
