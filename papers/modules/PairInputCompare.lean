import PairInputRounding

/-! Any integer thresholds with 3t ≤ 2y and ratio β = y/(y+t)
give the conditional comparison. Multiply both thresholds by the
same auxiliary integer to absorb the fixed losses in the grid. -/
namespace PairInput
open Finset Real Filter PairBound.Law
open scoped Classical
noncomputable section

variable {t y : ℕ} {β : ℝ}

theorem compare (tp : 0 < t) (gap : 3*t ≤ 2*y)
    (ratio : ((y:ℝ)+t)*β = y) (input : Positive β) :
    ∀ ε : ℝ, 0 < ε → ∃ γ : ℝ, 1 < γ ∧ Compare 1 γ (β+ε) := by
  intro ε ep
  have yp : 0 < y := by omega
  have bp : 0 < β := by
    by_contra! h
    have no := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ (y:ℝ)+t by positivity) h
    rw [ratio] at no
    exact (Nat.cast_pos.mpr yp).not_ge no
  obtain ⟨m,hi⟩ := exists_nat_gt (22/ε)
  have mp : 0 < m := Nat.cast_pos.mp (lt_trans (by positivity) hi)
  let k := y*m
  let T := t*(423*m)
  have kp : 1 ≤ k := Nat.mul_pos yp mp
  have large : 0 < T := by unfold T;positivity
  have room : 3*T ≤ 2*(423*k) := by
    unfold T k
    apply le_trans (le_of_eq (by ring : 3*(t*(423*m)) = 3*t*(423*m)))
    exact (Nat.mul_le_mul_right _ gap).trans_eq (by ring)
  have same : ((↑(423*k:ℕ):ℝ) + T)*β = ↑(423*k:ℕ) := by
    unfold T k
    push_cast
    calc
      _ = ((y:ℝ)+t)*β * (423*m) := by ring
      _ = _ := by rw [ratio];ring
  refine ⟨growth k,lt_add_of_pos_right _ (slack_bounds kp).1,
    uniform_at kp (by positivity) (scales large room same input) ?_⟩
  have low : m ≤ 423*k+T := by
    have bound : m ≤ k := Nat.le_mul_of_pos_left m yp
    omega
  have pay := (div_lt_iff₀ ep).mp hi
  have extra := mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr low) ep.le
  rw [Nat.cast_add] at extra
  rw [Nat.cast_add,Nat.cast_ofNat,Nat.cast_add]
  linarith only [same,pay,extra]

#print axioms compare
end
end PairInput
