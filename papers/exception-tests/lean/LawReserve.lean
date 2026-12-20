import LawTree
import TwinDecay

/-! A sublinear cost in the maximum number of observed residues.
The bound is independent of the number of primes used. -/
namespace PairBound.Law
open Finset Real WeightedGap Correlation
open scoped Classical
noncomputable section

variable {P Q A U : Finset ℕ} {p t m k N X b d z T Y : ℕ} {f : Masks} {F G : Test} {B C α : ℝ}

variable {x β L : ℝ}

lemma damp (xp : 0 ≤ x) (low : 1/2 ≤ β) (hi : β ≤ 1) :
    1+x ≤ exp (2*x^β) := by
  have small : x ≤ 2*x^β+(x^β)^2 := by
    rcases le_or_gt x 1 with l|l
    · have t : x ≤ x^β := by
        rcases eq_or_lt_of_le xp with e|e
        · exact e ▸ (by positivity)
        exact le_trans (rpow_one x).symm.le (rpow_le_rpow_of_exponent_ge e l hi)
      linarith [sq_nonneg (x^β)]
    have t : x ≤ (x^β)^2 := by
      rw [← rpow_natCast,← Real.rpow_mul xp]
      exact le_trans (rpow_one x).symm.le (rpow_le_rpow_of_exponent_le l.le (by push_cast;linarith))
    linarith [show 0 ≤ x^β by positivity]
  rw [two_mul,exp_add,← sq]
  apply le_trans _ (pow_le_pow_left₀ (by positivity) (add_one_le_exp (x^β)) 2)
  linarith

def decay (a : ℝ) (p : ℕ) := 1/(p:ℝ)^a
def cost (a : ℝ) := ∑' n, decay a n

lemma reserve_bound (low : 1/2 ≤ β) (hi : β ≤ 1) (lt : 1 < α*β)
    (lp : 0 ≤ L) (size : ∀ p ∈ P, ((f p).card:ℝ) ≤ L) :
    reserve f P α ≤ exp (2*(2*L)^β*cost (α*β)) := by
  have bp : 0 ≤ β := by linarith
  have s : Summable (decay (α*β)) := Real.summable_one_div_nat_rpow.mpr lt
  have k := s.sum_le_tsum P (fun n _ => by unfold decay;positivity)
  apply le_trans _ (exp_le_exp.mpr (mul_le_mul_of_nonneg_left k
    (by positivity : 0 ≤ 2*(2*L)^β)))
  rw [mul_sum,exp_sum]
  apply prod_le_prod₀ (fun _ _ => by positivity)
  intro p hp
  apply (damp (by positivity) low hi).trans
  apply exp_le_exp.mpr
  unfold decay
  rw [Real.div_rpow (by positivity) (by positivity), ← Real.rpow_mul (by positivity),
    ← mul_div_assoc,← mul_div_assoc,mul_one]
  gcongr
  exact size p hp

end
end PairBound.Law
