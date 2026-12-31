import StefFamily
namespace StefPrime
open Real Finset StefCount Filter
noncomputable section

def rate := 1/log 3
def poisson (k : ℕ) := exp (-rate)*rate^k/(k.factorial:ℝ)
def weight (c : ℕ → ℕ) (n : ℕ) := ∏ i ∈ range n, poisson (c i)
lemma gpos : 1 < log 3 := by linarith [log_three_gt_d9]
lemma alphaPos : 0 < 1-beta := by
  unfold beta
  have g := gpos
  have p : 0 < log 3 := by linarith
  linarith [div_pos one_pos p,div_pos (log_pos g) p]

lemma probEq (c : ℕ → ℕ) (n : ℕ) :
    weight c n * fac c n = exp (-rate * n - count c n * log (log 3)) := by
  rw [weight,fac,← prod_mul_distrib]
  have eq (k : ℕ) : poisson k * k.factorial = exp (-rate - k*log (log 3)) := by
    rw [poisson,div_mul_cancel₀ _ (by positivity),exp_sub,exp_nat_mul,
      exp_log (by linarith [gpos] : 0 < log 3)]
    simp only [rate,one_mul,inv_pow,div_eq_mul_inv]
  simp_rw [eq]
  rw [← exp_sum,sum_sub_distrib,sum_const,nsmul_eq_mul,← sum_mul, count, Nat.cast_sum,card_range,mul_comm (n:ℝ)]

lemma strip {c : ℕ → ℕ} {n : ℕ} (h : -log 3 ≤ pos c n) :
    weight c n * fac c n ≤ log 3 * exp (-(1-beta)*n) := by
  have g : 0 < log 3 := by linarith [gpos]
  rw [probEq, ← exp_log g, log_exp, ← exp_add, exp_le_exp]
  unfold pos at h
  unfold rate beta
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_right h (log_pos gpos).le]

structure Good (K : ℝ) (n : ℕ) (F : Paths) : Prop where
  unique : distinct F n
  terminal : ∀ c ∈ F, -log 3 ≤ pos c n
  first : ∀ c ∈ F, cost c n ≤ K
  last : ∀ c ∈ F, lastCost c n ≤ K

/-- No prime conditions. This is the input requested from the walk proof. -/
def Ballot : Prop := ∃ K d : ℝ, 0 < K ∧ 0 < d ∧ ∀ᶠ n : ℕ in Filter.atTop,
  ∃ F : Paths, Good K n F ∧ d / (n:ℝ)^((3:ℝ)/2) ≤ ∑ c ∈ F, weight c n

lemma pay {A J K : ℝ} {n : ℕ} {F : Paths} (ha : 1 < A)
    (h : Good K n F) (cut : fee A * exp (1-J)*K ≤ 1/2) :
    exp ((1-beta)*n) * (∑ c ∈ F, weight c n) ≤ 2*log 3*reciprocal (outputs A J n F) := by
  rw [totalMass ha _ _ h.unique,mul_sum,mul_sum]
  apply sum_le_sum
  intro c hc
  have w := (path ha J c n).2
  rw [(costs A J c n).1] at w
  have p := feePos ha
  have r : 1 ≤ 2 * (fac c n * mass (stock A J c n)) := by
    linarith only [w,cut,mul_le_mul_of_nonneg_left (h.first _ hc)
      (show 0 ≤ fee A * exp (1-J) by positivity)]
  have b : 0 ≤ weight c n := by
    have g : 0 < log 3 := by linarith [gpos]
    exact prod_nonneg fun i _ => by unfold poisson rate; positivity
  have aux : exp ((1-beta)*n) * (weight c n * fac c n) ≤ log 3 := by
    apply (mul_le_mul_of_nonneg_left (strip (h.terminal c hc)) (exp_pos _).le).trans
    rw [mul_left_comm, ← exp_add,neg_mul,add_neg_cancel,exp_zero,mul_one]
  have k := mul_le_mul_of_nonneg_left r (mul_nonneg (exp_pos ((1-beta)*n)).le b)
  linarith only [k,mul_le_mul_of_nonneg_right aux (mass_nn (stock A J c n))]
end
end StefPrime
#print axioms StefPrime.pay
