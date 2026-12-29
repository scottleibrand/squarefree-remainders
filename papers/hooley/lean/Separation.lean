import Leading
noncomputable section
namespace DeltaLimit

def primeAmp (a : ℝ) := ‖1 + wave a‖

lemma amp_sq (a : ℝ) : primeAmp a ^ 2 = 2 + 2*Real.cos a := by
  unfold primeAmp
  rw [Complex.sq_norm,Complex.normSq_add,Complex.normSq_one,
    Complex.normSq_eq_norm_sq, wave_one, one_mul, Complex.conj_re]
  unfold wave
  rw [mul_comm Complex.I, Complex.exp_ofReal_mul_I_re]
  ring

lemma amp_le (a : ℝ) : primeAmp a ≤ 2 := by
  refine (norm_add_le _ _).trans ?_
  rw [norm_one, wave_one]; norm_num

lemma deficit (a b : ℝ) :
    primeAmp a * primeAmp b ≤
    2 + Real.cos a + Real.cos b - 1/8*(Real.cos a - Real.cos b)^2 := by
  let u := primeAmp a
  let v := primeAmp b
  have h : 0 ≤ u+v := add_nonneg (norm_nonneg _) (norm_nonneg _)
  have k : u+v ≤ 4 := by unfold u v; linarith [amp_le a, amp_le b]
  have h1 : (u+v)^2 ≤ 16 := by nlinarith
  have id : (u+v)*(u-v) = 2*(Real.cos a - Real.cos b) := by
    unfold u v
    nlinarith [amp_sq a,amp_sq b]
  have step := mul_le_mul_of_nonneg_right h1 (sq_nonneg (u-v))
  rw [← mul_pow,id] at step
  unfold u v at step
  nlinarith only [step,amp_sq a,amp_sq b]

def cosine (S : Finset ℕ) (m z : ℕ → ℝ) (t : ℝ) :=
  ∑ p ∈ S, m p * Real.cos (z p*t)
def ampSum (S : Finset ℕ) (m z : ℕ → ℝ) (u v : ℝ) :=
  ∑ p ∈ S, m p * (primeAmp (z p*u) * primeAmp (z p*v))

lemma sum_deficit {S : Finset ℕ} {m : ℕ → ℝ} (hm : ∀ p ∈ S, 0 ≤ m p)
    (z : ℕ → ℝ) (u v : ℝ) :
    ampSum S m z u v ≤
      2*cosine S m z 0 + cosine S m z u + cosine S m z v -
      1/8*(cosine S m z 0 + (1/2)*(cosine S m z (2*u)+cosine S m z (2*v))
        - cosine S m z (u-v) - cosine S m z (u+v)) := by
  unfold cosine ampSum
  simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun p hp => ?_
  refine (mul_le_mul_of_nonneg_left (deficit (z p*u) (z p*v)) (hm p hp)).trans_eq ?_
  rw [mul_zero,Real.cos_zero,mul_left_comm (z p) 2 u,mul_left_comm (z p) 2 v,
    Real.cos_two_mul,Real.cos_two_mul,mul_sub (z p) u v,Real.cos_sub,mul_add (z p) u v,Real.cos_add]
  ring

def model (T u : ℝ) := T - Real.log (1+|u|)
lemma convex {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (T : ℝ) :
    2*model T (u+v) ≤ model T (2*u) + model T (2*v) := by
  have h := Real.log_le_log (show 0 < (1+2*u)*(1+2*v) by positivity)
    (show (1+2*u)*(1+2*v) ≤ (1+(u+v))*(1+(u+v)) by nlinarith [sq_nonneg (u-v)])
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity)] at h
  unfold model
  rw [abs_of_nonneg (by positivity : 0 ≤ u+v),abs_of_nonneg (by positivity : 0 ≤ 2*u),
    abs_of_nonneg (by positivity : 0 ≤ 2*v)]
  linarith

theorem separated {S : Finset ℕ} {m z : ℕ → ℝ} {T E U u v : ℝ}
    (hm : ∀ p ∈ S, 0 ≤ m p) (hu : |u| ≤ U) (hv : |v| ≤ U) (he : 0 ≤ E)
    (hc : ∀ t, |t| ≤ 2*U → |cosine S m z t - model T t| ≤ E) :
    ampSum S m z |u| |v| - 4*T ≤ 5*E + Real.log (kernel (u,v)) := by
  have un := abs_nonneg u
  have vn := abs_nonneg v
  have low (t : ℝ) (h : |t| ≤ 2*U) := (abs_le.mp (hc t h)).1
  have up (t : ℝ) (h : |t| ≤ 2*U) := (abs_le.mp (hc t h)).2
  have eq : 2*model T 0 + model T |u| + model T |v| -
      1/8*(model T 0 - model T (|u|-|v|)) - 4*T = Real.log (kernel (u,v)) := by
    unfold kernel model
    rw [Real.log_div one_ne_zero (by positivity), Real.log_one,
      Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
      Real.log_rpow (by positivity)]
    simp only [Real.norm_eq_abs,abs_abs,abs_zero,add_zero,Real.log_one]
    ring
  rw [← eq]
  linarith only [sum_deficit hm z |u| |v|,he,convex un vn T,
    up 0 (by rw [abs_zero]; linarith), up |u| (by rw [abs_abs]; linarith),
    up |v| (by rw [abs_abs]; linarith), low (2*|u|) (by rw [abs_of_nonneg (by positivity)]; linarith),
    low (2*|v|) (by rw [abs_of_nonneg (by positivity)]; linarith),
    up (|u|-|v|) (by rw [abs_le]; constructor <;> linarith),
    up (|u|+|v|) (by rw [abs_of_nonneg (by positivity)]; linarith)]
end DeltaLimit
