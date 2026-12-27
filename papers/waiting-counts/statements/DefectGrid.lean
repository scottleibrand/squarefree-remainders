import Mathlib.Algebra.MvPolynomial.SchwartzZippel
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace Defect
open Finset Real Filter
open scoped Classical
noncomputable section

open Fintype MvPolynomial
open scoped NNRat

lemma escape {k : ℕ} {P : MvPolynomial (Fin k) ℚ} (hp : P ≠ 0)
    {S : Finset ℚ} (big : P.totalDegree < S.card) :
    ∃ x : Fin k → ℚ, (∀ i, x i ∈ S) ∧ eval x P ≠ 0 := by
  have m := schwartz_zippel_totalDegree hp S
  have b : (P.totalDegree:ℚ≥0) < S.card := by exact_mod_cast big
  have p : (0:ℚ≥0) < S.card := lt_of_le_of_lt (by positivity) b
  have v := lt_of_le_of_lt m ((div_lt_one p).mpr b)
  by_contra! g
  have eq : ((piFinset (fun _ : Fin k => S)).filter fun f => eval f P = 0) =
      piFinset (fun _ : Fin k => S) := by
    refine filter_true_of_mem ?_
    exact fun x hx => g x (mem_piFinset.mp hx)
  rw [eq] at v
  simp only [card_piFinset,prod_const,card_univ,Fintype.card_fin,Nat.cast_pow,
    div_self (by positivity : (S.card:ℚ≥0)^k ≠ 0)] at v
  exact (lt_irrefl _) v

#print axioms escape
end
end Defect
