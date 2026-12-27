import SmoothPrimeSize

namespace Protected.Plant
open Finset Real Filter
noncomputable section

/-- Pick the number of initial primes so that their divisor count (times
the permitted multiplicity) covers a fresh prime q between y and 2y. -/
theorem choose {β D c : ℝ} (b0 : 0 ≤ β) (pd : 0 < D) (dc : D * log 2 + β > 1)
    (cd : D < c) :
    ∀ᶠ y : ℕ in atTop, ∃ k q : ℕ, q.Prime ∧ y < q ∧ (∀ i < k, P i < q) ∧
      q ≤ 2^k * ⌊exp (β * log q)⌋₊ ∧
      log (base k) ≤ c * log (log y) * log y := by
  let r := c/D
  have hr : 1 < r := (one_lt_div pd).mpr cd
  have hp : 0 < D*log 2+β-1 := by linarith
  have lg : Tendsto (fun y : ℕ => log y) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [below pd hr,Moment.ll.eventually (eventually_ge_atTop 1),eventually_ge_atTop 2,
    Moment.ll.eventually (Moment.suppress 0 (by norm_num) r),
    lg.eventually (eventually_ge_atTop (3*log 2/(D*log 2+β-1)))] with y u t hy s lg
  obtain ⟨q,pr,yq,qy⟩ := Nat.exists_prime_lt_and_le_two_mul y (by omega)
  let k := ⌊D*log y⌋₊
  have yp : (1:ℝ) < y := Nat.one_lt_cast.mpr hy
  have l := log_pos yp
  have kl : (k:ℝ) ≤ D*log y := Nat.floor_le (by positivity)
  have lk : D*log y < (k:ℝ)+1 := Nat.lt_floor_add_one _
  have small := u k kl
  refine ⟨k,q,pr,yq,?_,?_,?_⟩
  · intro i hi
    rw [zero_mul,exp_zero,one_mul,exp_log l] at s
    have e : r * log (log y) ≤ log y := by
      refine le_trans (mul_le_mul_of_nonneg_left ?_ (by linarith : 0 ≤ r)) s
      nlinarith
    have limit := small.trans ((exp_le_exp.mpr e).trans_eq (exp_log (by linarith : (0:ℝ) < y)))
    exact ((strict hi).trans_le (Nat.cast_le.mp limit)).trans yq
  · have ql : log q ≤ log 2 + log y := by
      rw [←log_mul (by norm_num) (by linarith : (y:ℝ) ≠ 0)]
      exact log_le_log (Nat.cast_pos.mpr pr.pos) (by exact_mod_cast qy)
    have yl := log_le_log (by linarith : (0:ℝ) < y) (Nat.cast_le.mpr yq.le)
    have g := (div_le_iff₀ hp).mp lg
    have log2 : 0 < log 2 := by linarith [Moment.two_log]
    have budget : log q ≤ (k:ℝ)*log 2 + (β*log q - log 2) := by
      linarith [mul_lt_mul_of_pos_right lk log2, mul_le_mul_of_nonneg_left yl b0]
    have eb := exp_le_exp.mpr budget
    rw [exp_log (Nat.cast_pos.mpr pr.pos),exp_add,exp_nat_mul,exp_log (by norm_num : (0:ℝ)<2),
      exp_sub,exp_log (by norm_num : (0:ℝ)<2)] at eb
    have one : 1 ≤ exp (β*log q) := one_le_exp_iff.mpr (mul_nonneg b0 (log_natCast_nonneg _))
    have floor : exp (β*log q)/2 ≤ (⌊exp (β*log q)⌋₊:ℝ) := by
      have z := Nat.le_floor (by simpa only [Nat.cast_one] using one : ((1:ℕ):ℝ) ≤ exp (β*log q))
      linarith [Nat.one_le_cast (α := ℝ) |>.mpr z,Nat.lt_floor_add_one (exp (β*log q))]
    exact_mod_cast eb.trans (mul_le_mul_of_nonneg_left floor (by positivity : 0 ≤ (2:ℝ)^k))
  have lpk := log_le_log (Nat.cast_pos.mpr (prime k).pos) small
  rw [log_exp] at lpk
  have eq : D * log y * (r * log (log y)) = c * log (log y) * log y := by
    unfold r
    field_simp
  exact (bill k).trans ((mul_le_mul kl lpk (log_natCast_nonneg _) (by positivity)).trans_eq eq)

#print axioms choose
end
end Protected.Plant
