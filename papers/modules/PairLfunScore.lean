import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! An additive function on monic polynomials with nonzero
constant term. It reads one coefficient at the top and three
at the bottom. On X−x it returns c x + b/x². -/
namespace PairLfun
open Finset Polynomial
open scoped Classical
noncomputable section
variable {F K : Type*} [Field F] [Field K] {P Q : F[X]} {c b : F}

def second (P : F[X]) : F :=
  (P.coeff 1 / P.coeff 0)^2 - 2*(P.coeff 2 / P.coeff 0)

def score (c b : F) (P : F[X]) := -(c * P.nextCoeff) + b * second P

lemma mul_coeff_two (P Q : F[X]) :
    (P*Q).coeff 2 = P.coeff 0 * Q.coeff 2 + P.coeff 1 * Q.coeff 1 +
      P.coeff 2 * Q.coeff 0 := by
  rw [coeff_mul,Finset.Nat.antidiagonal_eq_map]
  simp [sum_range_succ]
  rfl

lemma second_mul (p0 : P.coeff 0 ≠ 0) (q0 : Q.coeff 0 ≠ 0) :
    second (P*Q) = second P + second Q := by
  unfold second
  rw [mul_coeff_zero,mul_coeff_one,mul_coeff_two]
  field_simp
  ring

lemma score_mul (mp : P.Monic) (mq : Q.Monic)
    (p0 : P.coeff 0 ≠ 0) (q0 : Q.coeff 0 ≠ 0) (c b : F) :
    score c b (P*Q) = score c b P + score c b Q := by
  unfold score
  rw [mp.nextCoeff_mul mq,second_mul p0 q0]
  ring

lemma score_one (c b : F) : score c b 1 = 0 := by
  simp [score,second,nextCoeff,coeff_one]

lemma score_linear (c b x : F) : score c b (X-C x) = c*x + b*(x⁻¹)^2 := by
  simp [score,second,coeff_sub,coeff_X]

lemma score_map (g : F →+* K) (c b : F) (P : F[X]) :
    score (g c) (g b) (P.map g) = g (score c b P) := by
  simp [score,second,nextCoeff_map_eq,coeff_map,map_ofNat]

lemma coeff_pow_zero (P : F[X]) (n : ℕ) : (P^n).coeff 0 = (P.coeff 0)^n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ,pow_succ,mul_coeff_zero,ih]

lemma score_pow (mp : P.Monic) (p0 : P.coeff 0 ≠ 0) (c b : F) (n : ℕ) :
    score c b (P^n) = n • score c b P := by
  induction n with
  | zero => simp [score_one]
  | succ n ih =>
    have h : (P^n).coeff 0 ≠ 0 := by rw [coeff_pow_zero]; exact pow_ne_zero _ p0
    rw [pow_succ,score_mul (mp.pow n) mp h p0,ih,succ_nsmul]

#print axioms score_mul
#print axioms score_linear
end
end PairLfun
