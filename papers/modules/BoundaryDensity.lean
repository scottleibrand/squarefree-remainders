import BoundaryBinary

/-! The density of subsets below the threshold can decrease only
slowly as long as many slots remain unused. -/
namespace Boundary
open Finset BinaryLayer
noncomputable section
variable {H k n j : ℕ}

def share (H k n : ℕ) := ((viable H k n).card:ℝ)/H.choose k

lemma share_nn (H k n : ℕ) : 0 ≤ share H k n := by unfold share;positivity

lemma scaled (le : k ≤ H) (n : ℕ) :
    share H k n * H.choose k = (viable H k n).card := by
  exact div_mul_cancel₀ _ (by exact_mod_cast (Nat.choose_pos le).ne')

lemma step (low : 2^H ≤ n) (le : k < H) :
    share H (k+1) n ≤ share H k n ∧
    (share H k n - share H (k+1) n) * ((H:ℝ)-k) ≤ 2*share H k n := by
  have c : 0 < (H.choose k:ℝ) := Nat.cast_pos.mpr (Nat.choose_pos le.le)
  have hp : 0 < (H:ℝ)-k := sub_pos.mpr (by exact_mod_cast le)
  have v := binary_step low k
  have d := congrArg (Nat.cast : ℕ → ℝ) (Nat.choose_succ_right_eq H k)
  have a := Nat.cast_le (α:=ℝ) |>.mpr v.1
  have b := Nat.cast_le (α:=ℝ) |>.mpr v.2
  simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one,Nat.cast_sub le.le] at a b d
  rw [← scaled le n,← scaled le.le n,mul_assoc,d,← mul_assoc] at a
  rw [← scaled le n,← scaled le.le n,mul_assoc (share H (k+1) n),d,← mul_assoc] at b
  constructor
  · exact le_of_mul_le_mul_right (le_of_mul_le_mul_right a hp) c
  apply le_of_mul_le_mul_right _ c
  linarith only [b]

theorem many (low : 2^H ≤ n) (le : k+j ≤ H) :
    share H (k+j) n ≤ share H k n ∧
    (share H k n - share H (k+j) n) * ((H:ℝ)-k-j) ≤ 2*j*share H k n := by
  induction j with
  | zero => simp
  | succ j ih =>
    obtain ⟨a,b⟩ := ih (by omega)
    obtain ⟨p,q⟩ := step low (show k+j < H by omega)
    have t : share H (k+(j+1)) n ≤ share H k n := p.trans a
    refine ⟨t,?_⟩
    rw [Nat.cast_add] at q
    rw [Nat.cast_succ]
    change (share H k n - share H (k+j+1) n) * _ ≤ _
    linarith only [a,b,p,q]

#print axioms step
#print axioms many
end
end Boundary
