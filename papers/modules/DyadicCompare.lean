import DyadicGuess

/-! The error from replacing actual weights is independent of the sieve cutoff. -/
namespace DyadicEdge
open BinaryLayer hiding block
open Finset Representation Spread PowerStatement JointStatement
open ScreenStatement DyadicStatement Filter
open scoped Classical
noncomputable section
variable {h k B i j n t a r m T : ℕ} {s : Finset ℕ} {η δ : ℝ}

def slack (h r : ℕ) := ((h:ℝ)+1) / 2^h + 4*r / (h:ℝ)

theorem uniform_weights (eq : h = k+r) (rp : 0 < r) (tp : 0 < T) (B : ℕ) :
    (∑ i ∈ range (2^h),
      |EdgeLaw.predict B T (h+1) k r (input h i) - guess B T h r i|) / (2:ℝ)^h ≤
      slack h r := by
  have hp : 0 < h := by omega
  have lk : k ≤ h := by omega
  have u := sum_le_sum (s:=range (2^h)) (fun i hi => guess_error eq tp (mem_range.mp hi) B)
  rw [← sum_mul,sum_add_distrib,← Finset.mul_sum] at u
  have q : (0:ℝ) < h.choose k := Nat.cast_pos.mpr (Nat.choose_pos lk)
  have c : ((h+1).choose k:ℝ) ≤ ((h:ℝ)+1)*h.choose k := by
    have a : (h+1).choose k ≤ (h+1)*h.choose k := by
      rw [Nat.mul_comm,Nat.choose_mul_succ_eq]
      exact Nat.le_mul_of_pos_right _ (by omega)
    exact_mod_cast a
  rw [slack,div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ q
  refine (u.trans (add_le_add ((account h k).trans c)
    (mul_le_mul_of_nonneg_left (missing_sum hp rp) (by positivity)))).trans_eq ?_
  rw [show h.choose r = h.choose k from Nat.choose_symm_of_eq_add (by omega),pow_succ]
  field_simp
  ring

#print axioms uniform_weights

end
end DyadicEdge
