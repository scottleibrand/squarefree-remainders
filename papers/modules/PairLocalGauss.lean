import PairLocalStatement
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Character orthogonality and the ordinary Gauss sum are
unconditional. Coefficients live in the field of residues. -/
namespace PairLocal
open Finset
open scoped Classical
noncomputable section
variable {p : ℕ} [Fact p.Prime] {ψ : AddChar (ZMod p) ℂ} {t c d : ZMod p}

def twisted (ψ : AddChar (ZMod p) ℂ) (d : ZMod p) :=
  ∑ x, (quadraticChar (ZMod p) x : ℂ) * ψ (d*x)

lemma odd_char (odd : 2 < p) : ringChar (ZMod p) ≠ 2 := by
  rw [ZMod.ringChar_zmod_n]
  exact odd.ne'

lemma quad_norm {t : ZMod p} (nz : t ≠ 0) :
    ‖(quadraticChar (ZMod p) t : ℂ)‖ = 1 := by
  rcases quadraticChar_dichotomy nz with e|e <;> simp [e]

lemma linear_zero (pr : ψ.IsPrimitive) (nz : d ≠ 0) :
    (∑ x, ψ (d*x)) = 0 := by
  simp_rw [mul_comm d]
  rw [AddChar.sum_mulShift _ pr,ite_eq_right nz,Nat.cast_zero]

lemma twist_zero (odd : 2 < p) (ψ : AddChar (ZMod p) ℂ) :
    twisted ψ 0 = 0 := by
  simp only [twisted,zero_mul,AddChar.map_zero_eq_one,mul_one,← Int.cast_sum,
    quadraticChar_sum_zero (odd_char odd),Int.cast_zero]

lemma twist_norm (odd : 2 < p) (pr : ψ.IsPrimitive) (nz : d ≠ 0) :
    ‖twisted ψ d‖ = Real.sqrt p := by
  let χ : MulChar (ZMod p) ℂ := (quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ)
  have ne : χ ≠ 1 :=
    (MulChar.ringHomComp_ne_one_iff (f:=Int.castRingHom ℂ) (Int.cast_injective (α:=ℂ))).mpr
      (quadraticChar_ne_one (odd_char odd))
  have prim : (ψ.mulShift d).IsPrimitive := AddChar.IsPrimitive.of_ne_one (pr nz)
  have sq : (twisted ψ d)^2 = (quadraticChar (ZMod p) (-1) : ℂ)*p := by
    have e := gaussSum_sq ne ((quadraticChar_isQuadratic _).comp _) prim
    rw [ZMod.card] at e
    exact e
  symm
  apply (Real.sqrt_eq_iff_eq_sq (by positivity) (norm_nonneg _)).mpr
  rw [← norm_pow,sq,norm_mul,quad_norm (neg_ne_zero.mpr one_ne_zero),
    Complex.norm_natCast,one_mul]

#print axioms twist_norm
end
end PairLocal
