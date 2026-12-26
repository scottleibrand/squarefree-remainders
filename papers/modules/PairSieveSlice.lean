import PairSieveDiagonal
import PairSieveInject

/-! The finite square-sieve inequality. Every off-diagonal tent
has a common normalized bound B. The diagonal contribution loses
one power of the number of auxiliary primes. -/
namespace PairSieve
open Finset
open scoped Classical
noncomputable section
variable {P : Finset ℕ} {S : Finset (ℕ×ℕ)} {t : ℤ} {j : ℕ×ℕ → ℕ}
  {h p q L K V J : ℕ} {B : ℝ}

private theorem pair_bound (hp : 0 < h) (bp : 0 ≤ B) (pp : p.Prime) (qp : q.Prime)
    (off : p ≠ q → |tent h p q t L K| ≤ (L:ℝ)*K*B) :
    quad p h * quad q h * tent h p q t L K ≤
      (if q=p then (L:ℝ)*K*(L*(K/(h:ℝ)+1)) else 0) + (L:ℝ)*K*B := by
  have norm : |quad p h * quad q h| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_mul (quad_abs pp h) (quad_abs qp h) (abs_nonneg _) zero_le_one).trans
      (by norm_num)
  apply (le_abs_self _).trans
  rw [abs_mul]
  apply (mul_le_of_le_one_left (abs_nonneg _) norm).trans
  by_cases e : q=p
  · subst q
    rw [ite_eq_left rfl]
    exact (diagonal hp pp L K t).trans (le_add_of_nonneg_right (by positivity))
  rw [ite_eq_right e,zero_add]
  exact off (Ne.symm e)

theorem upper (hp : 0 < h) (bp : 0 ≤ B) (pr : ∀ p ∈ P, p.Prime)
    (off : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → |tent h p q t L K| ≤ (L:ℝ)*K*B) :
    ∑ x ∈ sites L K, value P h t x ≤
      (P.card:ℝ)*((L:ℝ)*K*(L*(K/(h:ℝ)+1)) + (P.card:ℝ)*(L*K*B)) := by
  rw [moment]
  have row (p) (m : p ∈ P) :
      ∑ q ∈ P, quad p h * quad q h * tent h p q t L K ≤
        (L:ℝ)*K*(L*(K/(h:ℝ)+1)) + (P.card:ℝ)*(L*K*B) := by
    apply (sum_le_sum fun q n => pair_bound hp bp (pr p m) (pr q n) (off p m q n)).trans
    rw [sum_add_distrib,sum_ite_eq',ite_eq_left m,sum_const,nsmul_eq_mul]
  apply (sum_le_sum row).trans
  rw [sum_const,nsmul_eq_mul]

theorem slice_bound (hp : 0 < h) (vp : 0 < V) (jp : 0 < J) (bp : 0 ≤ B)
    (s : Slice h V J t S j) (pc : 0 < P.card)
    (aux : ∀ p ∈ P, Aux h p t ∧ p < V)
    (off : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → |tent h p q t (4*V) (2*J)| ≤
      ((4*V:ℕ):ℝ)*(2*J:ℕ)*B) :
    (S.card:ℝ) ≤ 4*((4*V:ℝ)*(2*J/(h:ℝ)+1)/P.card+B) := by
  have m := (inject hp s aux).trans (upper hp bp (fun p n => (aux p n).1.1) off)
  push_cast at m
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (2:ℝ)*V*J*(P.card:ℝ)^2)
  calc
    _ = (S.card:ℝ)*(2*V)*J*(P.card:ℝ)^2 := by ring
    _ ≤ _ := m
    _ = _ := by
      field_simp

#print axioms slice_bound
end
end PairSieve
