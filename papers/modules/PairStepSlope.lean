import PairStepData

/-! At order k in Y, the coefficient in X has degree at most i+s+3k.
In particular the number of vanishing conditions for the entire
auxiliary polynomial depends only on I, S and the requested multiplicity. -/
namespace PairStep
open Polynomial Finset
variable {K : Type*} [Field K]

def DegreeControl (u : ℕ) (F : K[X][X]) : Prop :=
  ∀ k : ℕ, (F.coeff k).natDegree ≤ u + 3*k

namespace DegreeControl
variable {u v : ℕ} {F G : K[X][X]}

theorem add (h : DegreeControl u F) (g : DegreeControl u G) :
    DegreeControl u (F+G) := by
  intro k
  rw [coeff_add]
  exact (natDegree_add_le_of_le (h k) (g k)).trans (max_le (le_refl _) (le_refl _))

theorem sub (h : DegreeControl u F) (g : DegreeControl u G) :
    DegreeControl u (F-G) := by
  intro k
  rw [coeff_sub]
  exact (natDegree_sub_le_of_le (h k) (g k)).trans (max_le (le_refl _) (le_refl _))

theorem mul (h : DegreeControl u F) (g : DegreeControl v G) :
    DegreeControl (u+v) (F*G) := by
  intro k
  rw [coeff_mul]
  apply natDegree_sum_le_of_forall_le
  intro e he
  have eq := mem_antidiagonal.mp he
  exact (natDegree_mul_le_of_le (h e.1) (g e.2)).trans (by omega)

theorem constant {P : K[X]} (h : P.natDegree ≤ u) : DegreeControl u (C P) := by
  intro k
  rw [coeff_C]
  split
  · omega
  · simp

theorem one : DegreeControl 0 (1:K[X][X]) := by
  simpa using constant (natDegree_one (R := K)).le

theorem pow (h : DegreeControl u F) (k : ℕ) : DegreeControl (k*u) (F^k) := by
  induction k with
  | zero => simpa using (one (K := K))
  | succ k ih =>
    rw [pow_succ, Nat.succ_mul]
    exact ih.mul h

theorem pow_zero (h : DegreeControl 0 F) (k : ℕ) : DegreeControl 0 (F^k) := by
  simpa using h.pow k

theorem widen (h : DegreeControl u F) (e : u ≤ v) : DegreeControl v F :=
  fun k => (h k).trans (Nat.add_le_add_right e _)

theorem y : DegreeControl 0 (X : K[X][X]) := by
  intro k
  rw [coeff_X]
  split <;> simp

theorem mixed {d : ℕ} (h : d ≤ 3) :
    DegreeControl 0 ((C (X:K[X]))^d * X) := by
  intro k
  cases k with
  | zero => simp
  | succ k =>
    rw [coeff_mul_X, ← map_pow, coeff_C]
    split
    · rw [natDegree_X_pow]
      omega
    · simp

theorem const_const (a : K) : DegreeControl 0 (C (C a)) :=
  constant (natDegree_C _).le

theorem frob (h : DegreeControl 0 F) (p n : ℕ) : DegreeControl 0 (frobSum p n F) := by
  intro k
  rw [frobSum, finsetSum_coeff]
  exact natDegree_sum_le_of_forall_le _ _ (fun i _ => h.pow_zero (p^i) k)

theorem jump_control (q : ℕ) (c b : K) :
    DegreeControl 0 (jump q (C (C c)) (C (C b)) (C X) X) := by
  have mix2 := mixed (K := K) (d := 2) (by decide)
  have mix3 := mixed (K := K) (d := 3) (by decide)
  unfold jump
  rw [mul_assoc (C (C c)), sq (X : K[X][X]), ← mul_assoc ((C (X:K[X]))^2)]
  exact ((const_const c).mul mix3).sub (((const_const b).mul
    ((y.add y).add (mix2.mul y))).mul ((one.add mix2).pow_zero _))

theorem path_control : DegreeControl 1 (path (C (X:K[X])) X) :=
  (constant natDegree_X_le).add ((mixed (d := 3) (by decide)).widen (by decide))

end DegreeControl

theorem nearby_degree {I p S : ℕ} (n q : ℕ) (c b : K) (z : Index I p S) (k : ℕ) :
    ((nearby n q c b z).coeff k).natDegree ≤ I+S+3*k := by
  have path_ok : DegreeControl z.1.val (path (C (X:K[X])) X ^ z.1.val) := by
    simpa using (DegreeControl.path_control (K := K)).pow z.1.val
  have xs : DegreeControl z.2.2.val ((C (X:K[X])) ^ z.2.2.val) := by
    simpa using (DegreeControl.constant (K := K) natDegree_X_le).pow z.2.2.val
  have last := ((DegreeControl.jump_control q c b).frob p n).pow_zero z.2.1.val
  exact (((path_ok.mul xs).mul last) k).trans (by omega)

#print axioms PairStep.nearby_degree
end PairStep
