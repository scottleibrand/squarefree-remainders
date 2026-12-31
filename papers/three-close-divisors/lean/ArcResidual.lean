import ArcPoly

/-! A certificate for a logarithm and two primitive functions on one
interval, one reciprocal and one inverse cube root. -/
noncomputable section
namespace AiryODE.Arc
open Poly

def logR (X Y F : Poly) (w q : ℤ) :=
  add (mul (mul X Y) (jet F)) [w*q^2]

def areaR (Y F I : Poly) (q : ℤ) :=
  add (mul (mul Y F) (jet I)) [-(q^3)]

def sqr (P : Poly) := mul P P
def cube (P : Poly) := mul (sqr P) P

def priceR (X Y F P : Poly) (q : ℤ) :=
  add (smul 2 (mul (sqr (mul (mul X Y) F)) (cube (jet P)))) [-(q^9)]

variable {X Y F I P : Poly} {t : ℝ} {q w E : ℤ}

theorem residual (h : |t| ≤ 1) (hq : 0 < q) (he : 0 < E)
    {p : Poly} {n : ℕ} (a : Poly.norm p * E ≤ q^n) :
    |eval p t / (q:ℝ)^n| ≤ 1/(E:ℝ) := by
  have b : (0:ℝ) < q := Int.cast_pos.mpr hq
  have e : (0:ℝ) < E := Int.cast_pos.mpr he
  rw [abs_div,abs_of_pos (by positivity : 0 < (q:ℝ)^n),div_le_div_iff₀ (by positivity) e,
    one_mul]
  exact (mul_le_mul_of_nonneg_right (bound p t h) e.le).trans (by exact_mod_cast a)

theorem log_residual (h : |t| ≤ 1) (hq : 0 < q) (he : 0 < E)
    (a : Poly.norm (logR X Y F w q) * E ≤ q^3) :
    |approx X q t * approx Y q t * approx (jet F) q t + (w:ℝ)/q| ≤ 1/(E:ℝ) := by
  refine le_trans (le_of_eq ?_) (residual h hq he a)
  have b : (0:ℝ) < q := Int.cast_pos.mpr hq
  rw [logR,eval_add,eval_mul,eval_mul,eval_single,Int.cast_mul,Int.cast_pow]
  unfold approx
  congr 1
  field_simp

theorem area_residual (h : |t| ≤ 1) (hq : 0 < q) (he : 0 < E)
    (a : Poly.norm (areaR Y F I q) * E ≤ q^3) :
    |approx Y q t * approx F q t * approx (jet I) q t - 1| ≤ 1/(E:ℝ) := by
  refine le_trans (le_of_eq ?_) (residual h hq he a)
  have b : (0:ℝ) < q := Int.cast_pos.mpr hq
  rw [areaR,eval_add,eval_mul,eval_mul,eval_single,Int.cast_neg,Int.cast_pow]
  unfold approx
  congr 1
  field_simp
  ring

theorem price_residual (h : |t| ≤ 1) (hq : 0 < q) (he : 0 < E)
    (a : Poly.norm (priceR X Y F P q) * E ≤ q^9) :
    |2 * (approx X q t * approx Y q t * approx F q t)^2 *
      (approx (jet P) q t)^3 - 1| ≤ 1/(E:ℝ) := by
  refine le_trans (le_of_eq ?_) (residual h hq he a)
  have b : (0:ℝ) < q := Int.cast_pos.mpr hq
  simp only [priceR,sqr,cube,eval_add,eval_smul,eval_mul,eval_single,Int.cast_neg,
    Int.cast_pow,Int.cast_ofNat,approx]
  congr 1
  field_simp
  ring

theorem approx_cap (h : |t| ≤ 1) (hq : 0 < q) {p : Poly} {n : ℤ}
    (a : Poly.norm p ≤ n*q) : |approx p q t| ≤ n := by
  have b : (0:ℝ) < q := Int.cast_pos.mpr hq
  rw [approx,abs_div,abs_of_pos b,div_le_iff₀ b]
  exact (bound _ _ h).trans (by exact_mod_cast a)

#print axioms log_residual
#print axioms area_residual
#print axioms price_residual
#print axioms approx_cap
end AiryODE.Arc
