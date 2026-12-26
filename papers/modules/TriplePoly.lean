import TripleBound
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.ZMod.Basic

/-! Univariate polynomials in coefficient-vector form. -/
namespace PairBound.Triple
open Matrix Finset
open scoped Classical

variable {ι : Type} {S T : Finset ι} {x y : ι → ℤ}
  {d e U W R L Z H M k j i : ℕ} {m z : ℤ}
open Polynomial
variable {K : Type} [CommRing K]

abbrev Coeff (d : ℕ) := Fin (d+1) → ℤ

noncomputable def poly (c : Fin (d+1) → K) : K[X] := ∑ j, C (c j)*X^j.val

def val (c : Fin (d+1) → K) (x : K) := ∑ j, x^j.val*c j

lemma poly_degree (c : Fin (d+1) → K) : (poly c).natDegree ≤ d :=
  natDegree_sum_le_of_forall_le _ _ fun i _ =>
    (natDegree_C_mul_X_pow_le _ _).trans (Nat.le_of_lt_succ i.isLt)

lemma poly_coeff (c : Fin (d+1) → K) (i : Fin (d+1)) :
    (poly c).coeff i.val = c i := by
  simp only [poly,finsetSum_coeff,coeff_C_mul_X_pow,← Fin.ext_iff,Fintype.sum_ite_eq]

lemma poly_eval (c : Fin (d+1) → K) (x : K) : (poly c).eval x = val c x := by
  simp only [poly,eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X,val,mul_comm]

lemma poly_zero [IsDomain K] {z : ι → K} {F : K[X]}
    (inj : Set.InjOn z ↑S) (root : ∀ i ∈ S, F.eval (z i) = 0)
    (many : F.natDegree < S.card) : F = 0 := by
  have one : Function.Injective (fun i : ↥S => z i) :=
    fun i j h => Subtype.ext (inj i.property j.property h)
  exact eq_of_natDegree_lt_card_of_eval_eq F 0 one
    (fun i => (root i i.property).trans (eval_zero.symm))
    (by simpa using many)

lemma identically [IsDomain K] {z : ι → K} {c : Fin (d+1) → K}
    (inj : Set.InjOn z ↑S) (root : ∀ i ∈ S, val c (z i) = 0)
    (many : d < S.card) : c = 0 := by
  have e := poly_zero (F:=poly c) inj (fun i hi => (poly_eval ..).trans (root i hi))
    ((poly_degree c).trans_lt many)
  funext i
  rw [← poly_coeff c i,e,coeff_zero,Pi.zero_apply]

lemma constant_value [IsDomain K] {z : ι → K} {c : Fin (d+1) → K} {v : K}
    (inj : Set.InjOn z ↑S) (root : ∀ i ∈ S, val c (z i) = v)
    (many : d < S.card) : ∀ t, val c t = v := by
  have one : Function.Injective (fun i : ↥S => z i) :=
    fun i j h => Subtype.ext (inj i.property j.property h)
  have e := eq_of_natDegree_lt_card_of_eval_eq (poly c) (C v) one
    (fun i => (poly_eval ..).trans ((root i i.property).trans eval_C.symm))
    (by simpa using (poly_degree c).trans_lt many)
  intro t
  rw [← poly_eval,e,eval_C]

end PairBound.Triple
