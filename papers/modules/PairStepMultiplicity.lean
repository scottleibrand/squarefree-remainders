import PairStepEvaluate
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Algebra.CharP.Algebra

/-! Work locally in K[Z]/(Z−x)^m. The parameter Y=(Z−x)/x³
satisfies Y^m=0 and Z=path x Y. Thus the vanishing conditions from
linear algebra enforce multiplicity m at every chosen point. -/
namespace PairStep
open Polynomial Finset
variable {K : Type*} [Field K] {I p n S m : ℕ}

theorem multiplicity [Fact p.Prime] [CharP K p]
    {x c b a : K} (hx : x ≠ 0) (fixed : x^(p^n) = x)
    (fiber : frobSum p n (c*x+b*(x⁻¹)^2) = a)
    (large : 2 ≤ p^n) (hq : p^n = I*p) (hi : ∀ i < n, p^i ≤ I)
    (mp : 0 < m) (mq : m ≤ p^n) (w : Index I p S → K)
    (vanish : X^m ∣ combine (nearby n (p^n) c b) (fun i => C (w i))) :
    (X-C x)^m ∣ combine (trial (p^n) (numerator p n I c b a)) w := by
  let P : K[X] := (X-C x)^m
  let : Nontrivial (AdjoinRoot P) := AdjoinRoot.nontrivial P (by
    apply ne_of_gt
    rw [← natDegree_pos_iff_degree_pos]
    simpa [P, natDegree_pow] using mp)
  let f := AdjoinRoot.mk P
  let φ := AdjoinRoot.of P
  let : CharP (AdjoinRoot P) p := charP_of_injective_ringHom φ.injective p
  let y := φ ((x^3)⁻¹) * (f X - φ x)
  let g := eval₂RingHom (φ.comp (evalRingHom x)) y
  have gc (a : K) : g (C (C a)) = f (C a) := by
    simp only [g, coe_eval₂RingHom, eval₂_C, RingHom.comp_apply, coe_evalRingHom, eval_C]
    rfl
  have gx : g (C X) = φ x := by
    simp only [g, coe_eval₂RingHom, eval₂_C, RingHom.comp_apply, coe_evalRingHom, eval_X]
  have gy : g X = y := eval₂_X _ _
  have peq : f X = path (g (C X)) (g X) := by
    rw [gx, gy, path]
    unfold y
    rw [← mul_assoc, ← map_pow, ← map_mul, mul_inv_cancel₀ (pow_ne_zero _ hx), map_one,
      one_mul, add_sub_cancel]
  have nil : (g X)^m = 0 := by
    have cube : (f X - φ x)^m = 0 := by
      change (f X - f (C x))^m = 0
      rw [← map_sub, ← map_pow]
      exact AdjoinRoot.mk_self
    rw [gy, show y = _ from rfl, mul_pow, cube, mul_zero]
  have fixed' : (g (C X))^(p^n) = g (C X) := by rw [gx, ← map_pow, fixed]
  have inp : g (C X)^2 * φ (c*x+b*(x⁻¹)^2) = f (C c)*g (C X)^3+f (C b) := by
    rw [gx]
    change φ x ^ 2 * φ _ = φ c * φ x ^ 3 + φ b
    rw [← map_pow, ← map_pow, ← map_mul, ← map_mul, ← map_add]
    apply congrArg φ
    have inv : x^2 * (x⁻¹)^2 = 1 := by rw [← mul_pow, mul_inv_cancel₀ hx, one_pow]
    rw [mul_add, mul_left_comm _ b, inv, mul_one]
    ring
  have tr : frobSum p n (φ (c*x+b*(x⁻¹)^2)) = f (C a) := by
    rw [← map_frobSum, fiber]
    rfl
  apply AdjoinRoot.mk_eq_zero.mp
  exact local_vanish large hq hi mq f g gc peq nil fixed' inp tr w vanish

theorem count {s : Finset K} {G : K[X]} (nz : G ≠ 0)
    (at_all : ∀ x ∈ s, (X-C x)^m ∣ G) :
    m*s.card ≤ G.natDegree := by
  have disj : (s : Set K).Pairwise (Function.onFun IsCoprime fun x => (X-C x)^m) := by
    intro a _ b _ ne
    exact (isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr ne))).pow
  have le := natDegree_le_of_dvd (prod_dvd_of_coprime disj at_all) nz
  rw [natDegree_prod _ _ (fun x _ => pow_ne_zero _ (X_sub_C_ne_zero x))] at le
  simpa [natDegree_pow, Nat.mul_comm] using le

#print axioms PairStep.multiplicity
#print axioms PairStep.count
end PairStep
