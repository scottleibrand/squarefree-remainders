import PairForms
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.ComputeDegree
import Mathlib.Data.Int.ModEq
import Mathlib.NumberTheory.DiophantineApproximation.Basic

/-! Intersect a homogeneous cubic level set with a family of parallel
lines. Only one intercept can have identically zero restriction. -/
namespace PairBound
open Finset Polynomial
open scoped Classical
noncomputable section

def Cubic.pencil (f : Cubic) (a b t k : ℤ) : Polynomial ℤ :=
  let w := C a*X+C t
  let z := C b*X
  C f.a*w^3 + C f.b*w^2*z + C f.c*w*z^2 + C f.d*z^3 - C (b^3*k)

lemma degree_pencil (f : Cubic) (a b t k : ℤ) :
    (f.pencil a b t k).natDegree ≤ 3 := by
  dsimp only [Cubic.pencil]
  compute_degree!

lemma eval_pencil (f : Cubic) (a b t k v : ℤ) :
    (f.pencil a b t k).eval v = f.eval (a*v+t) (b*v) - b^3*k := by
  simp [Cubic.pencil,Cubic.eval]

lemma evaluating (f : Cubic) {a b t k u v : ℤ}
    (line : b*u-a*v = t) (level : f.eval u v = k) :
    (f.pencil a b t k).eval v = 0 := by
  rw [eval_pencil,← line,← level,show a*v+(b*u-a*v) = b*u by ring]
  unfold Cubic.eval
  ring

lemma exceptional (f : Cubic) {a b t k : ℤ} (e : f.pencil a b t k = 0) :
    f.a*t^3 = b^3*k := by
  have h := eval_pencil f a b t k 0
  rw [e] at h
  simpa [Cubic.eval,sub_eq_zero] using h.symm

lemma unique (f : Cubic) {a b t w k : ℤ} (bn : b ≠ 0) (kn : k ≠ 0)
    (et : f.pencil a b t k = 0) (ew : f.pencil a b w k = 0) : t = w := by
  have c := exceptional f et
  have nz : f.a ≠ 0 := left_ne_zero_of_mul (c.symm ▸ mul_ne_zero (pow_ne_zero _ bn) kn :
    f.a * t^3 ≠ 0)
  apply (Odd.strictMono_pow (R:=ℤ) (by decide : Odd 3)).injective
  exact mul_left_cancel₀ nz (c.trans (exceptional f ew).symm)

end
end PairBound
