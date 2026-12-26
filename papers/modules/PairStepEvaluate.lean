import PairStepJump

/-! Transfer vanishing of the local expression into the univariate
trial polynomial. The notation f and g represents evaluation at Z,
and at (x,Y), respectively. -/
namespace PairStep
open Polynomial Finset
variable {K R : Type*} [CommRing K] [CommRing R] {I p n S q : ℕ}

private theorem factor {j : ℕ} (hj : j ≤ p) (hq : q = I*p) (x B : R) :
    x^(2*I*(p-j)) * (x^(2*I)*B)^j = x^(2*q) * B^j := by
  rw [mul_pow, ← pow_mul, ← mul_assoc, ← pow_add, ← Nat.mul_add,
    Nat.sub_add_cancel hj, Nat.mul_assoc, hq]

private theorem eval_trial (f : K[X] →+* R)
    {F : K[X]} {B : R} (hq : q = I*p) (z : Index I p S)
    (val : f F = (f X)^(2*I)*B) :
    f (trial q F z) = (f X)^(2*q)*((f X)^z.1.val * ((f X)^q)^z.2.2.val * B^z.2.1.val) := by
  simp only [trial, map_mul, map_pow, val]
  rw [mul_assoc, factor z.2.1.isLt.le hq, pow_add, pow_mul]
  ring

private theorem eval_nearby {c b : K} (n q : ℕ) (g : K[X][X] →+* R) (z : Index I p S) :
    g (nearby n q c b z) =
      path (g (C X)) (g X) ^ z.1.val * (g (C X)) ^ z.2.2.val *
      frobSum p n (jump q (g (C (C c))) (g (C (C b))) (g (C X)) (g X)) ^ z.2.1.val := by
  simp only [nearby, path, jump, map_mul, map_pow, map_add, map_sub, map_one, map_frobSum]

theorem local_vanish [Fact p.Prime] [CharP R p] {c b a : K} {m : ℕ}
    (large : 2 ≤ p^n) (hq : p^n = I*p) (hi : ∀ i < n, p^i ≤ I)
    (mq : m ≤ p^n) (f : K[X] →+* R) (g : K[X][X] →+* R)
    (compat : ∀ v, g (C (C v)) = f (C v))
    (path_eq : f X = path (g (C X)) (g X))
    (nil : (g X)^m = 0) (fixed : (g (C X))^(p^n) = g (C X))
    {A : R} (input : g (C X)^2*A = f (C c)*g (C X)^3+f (C b))
    (fiber : frobSum p n A = f (C a)) (w : Index I p S → K)
    (vanish : X^m ∣ combine (nearby n (p^n) c b) (fun i => C (w i))) :
    f (combine (trial (p^n) (numerator p n I c b a)) w) = 0 := by
  have nilq := pow_eq_zero_of_le mq nil
  have fixed' : f X ^ (p^n) = g (C X) := by rw [path_eq, path_pow fixed nilq]
  have jump_eq : (f X)^2*(A+jump (p^n) (f (C c)) (f (C b)) (g (C X)) (g X)) =
      f (C c)*(f X)^3+f (C b) := by
    rw [path_eq]
    exact jump_identity large nilq input
  have val := eval_numerator f hi jump_eq fiber
  have eq : f (combine (trial (p^n) (numerator p n I c b a)) w) =
      (f X)^(2*p^n) * g (combine (nearby n (p^n) c b) (fun i => C (w i))) := by
    rw [combine, combine, map_sum, map_sum, mul_sum]
    apply sum_congr rfl
    intro z _
    rw [map_mul, map_mul, eval_trial f hq z val, eval_nearby, compat, compat,
      compat, fixed', ← path_eq]
    ring
  rw [eq]
  have zero : g (combine (nearby n (p^n) c b) (fun i => C (w i))) = 0 := by
    obtain ⟨P, hp⟩ := vanish
    rw [hp, map_mul, map_pow, nil, zero_mul]
  rw [zero, mul_zero]

#print axioms PairStep.local_vanish
end PairStep
