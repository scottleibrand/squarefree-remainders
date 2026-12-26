import LayerDigits
import Mathlib.Data.Nat.Choose.Vandermonde

/-! At a given scale a certificate is just an integer binomial inequality.
Any (a,b,d) satisfying it may be used without logarithms or Stirling. -/
namespace BinaryLayer
open Finset
noncomputable section
variable {a b d i j m n r : ℕ}

structure Block (a b d : ℕ) : Prop where
  width : 0 < a
  overlap : a + 2 ≤ 2*d
  choices : 2^(d+1) ≤ a.choose b

lemma up (lo : i ≤ j) (hi : j ≤ n/2) : n.choose i ≤ n.choose j := by
  induction j, lo using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih =>
    exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))

lemma inward (lo : i ≤ j) (hi : j+i ≤ n) : n.choose i ≤ n.choose j := by
  by_cases h : j ≤ n/2
  · exact up lo h
  rw [← Nat.choose_symm (show j ≤ n by omega)]
  exact up (by omega) (by omega)

lemma rectangle (a b m n : ℕ) :
    a.choose b * m.choose n ≤ (a+m).choose (b+n) := by
  rw [Nat.add_choose_eq]
  exact single_le_sum (f:=fun z : ℕ × ℕ => a.choose z.1*m.choose z.2)
    (fun _ _ => Nat.zero_le _) (mem_antidiagonal.mpr (show (b,n).1+(b,n).2=b+n from rfl))

lemma repeated (a b r : ℕ) : (a.choose b)^r ≤ (a*r).choose (b*r) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ,Nat.mul_succ,Nat.mul_succ]
    exact (Nat.mul_le_mul_right _ ih).trans (rectangle ..)

lemma payoff (blk : Block a b d) (lo : b*r ≤ i) (hi : i+b*r ≤ a*r) :
    2^r * 2^(d*r) ≤ (a*r).choose i := by
  rw [← pow_add,show r+d*r=(d+1)*r by ring,pow_mul]
  exact (Nat.pow_le_pow_left blk.choices _).trans ((repeated ..).trans (inward lo hi))

theorem example_block : Block 200 24 101 :=
  ⟨by decide,by decide,by decide +kernel⟩

#print axioms payoff
#print axioms example_block
end
end BinaryLayer
