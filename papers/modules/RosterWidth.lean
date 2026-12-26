import RosterStatement
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Analysis.Complex.Exponential

/-! Choose the least width W whose factorial exceeds the budget M.
The previous factorial is at most M, so every exponential cost in W
is bounded by a constant times an arbitrarily small power of M. -/
namespace Roster
open Filter Real
open scoped Classical
noncomputable section

private lemma enough (n : ℕ) (big : 6 ≤ n) : 2^(n+1) < n.factorial := by
  induction n, big using Nat.le_induction with
  | base => decide
  | succ n big ih =>
    rw [Nat.factorial_succ,pow_succ',Nat.mul_comm (n+1)]
    exact (Nat.mul_lt_mul_of_pos_left ih (by decide : 0 < 2)).trans_le
      (by rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ (by omega))

private lemma growth {q ε : ℝ} (qp : 0 < q) (sp : 0 < ε) (w : ℕ) :
    q^w ≤ (exp (q^ε⁻¹))^ε * (w.factorial:ℝ)^ε := by
  let t := q^ε⁻¹
  have tp : 0 < t := rpow_pos_of_pos qp _
  have fp : 0 < (w.factorial:ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have h := (div_le_iff₀ fp).mp (pow_div_factorial_le_exp t tp.le w)
  have k := rpow_le_rpow (by positivity) h sp.le
  rw [mul_rpow (exp_pos _).le fp.le,← rpow_natCast_mul tp.le,
    mul_comm, rpow_mul_natCast tp.le,show t^ε = q from rpow_inv_rpow qp.le sp.ne'] at k
  exact k

theorem width {C η ε : ℝ} (cp : 0 < C) (ep : 0 < η) (sp : 0 < ε) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ X : ℕ in Filter.atTop,
      ∀ M : ℝ, 1 ≤ M → M ≤ X → ∃ W : ℕ, W ≤ Nat.log 2 X ∧ M < (W.factorial:ℝ) ∧
        Real.exp (C*W) ≤ η^W * (A*M^ε) := by
  let q := exp C / η
  have qp : 0 < q := div_pos (zero_lt_one.trans_le (one_le_exp_iff.mpr cp.le)) ep
  let A := q * (exp (q^ε⁻¹))^ε
  refine ⟨A,by unfold A; positivity,?_⟩
  filter_upwards [eventually_ge_atTop (2^6)] with X big
  intro M lo hi
  have cap : M < ((Nat.log 2 X).factorial:ℝ) :=
    hi.trans_lt (Nat.cast_lt.mpr ((Nat.lt_pow_succ_log_self (by decide : 1 < 2) X).trans
      (enough _ (Nat.le_log_of_pow_le (by decide) big))))
  have ex : ∃ W : ℕ, M < (W.factorial:ℝ) := ⟨_,cap⟩
  have hit : M < ((Nat.find ex).factorial:ℝ) := Nat.find_spec ex
  refine ⟨Nat.find ex,Nat.find_min' ex cap,hit,?_⟩
  have nz : Nat.find ex ≠ 0 := by
    intro e
    rw [e,Nat.factorial_zero,Nat.cast_one] at hit
    exact hit.not_ge lo
  obtain ⟨w,e⟩ := Nat.exists_eq_succ_of_ne_zero nz
  have prev : (w.factorial:ℝ) ≤ M := le_of_not_gt
    (Nat.find_min ex (show w < Nat.find ex by omega))
  rw [mul_comm,exp_nat_mul,← div_le_iff₀' (pow_pos ep _),← div_pow,e,pow_succ']
  change q * q^w ≤ A*M^ε
  rw [show A=q*(exp (q^ε⁻¹))^ε from rfl,mul_assoc]
  exact mul_le_mul_of_nonneg_left ((growth qp sp w).trans
    (mul_le_mul_of_nonneg_left (rpow_le_rpow (by positivity) prev sp.le) (by positivity))) qp.le

#print axioms width

end
end Roster
