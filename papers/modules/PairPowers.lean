import PairConfig

/-! Specialization to geometric ranges R^i < q,r ≤ R^(i+1).
The grid can be chosen a little finer than the minimum, with just
four extra powers of the base R. -/
namespace PairBound
open Finset Filter

def gridPower (k i : ℕ) := 10*k+(12*k-i)+4
def widthPower (k i : ℕ) := min (i+1) (36*k-2*i)

variable {R k i j : ℕ}

theorem scale_range (rp : 4 ≤ R) (kp : 2 ≤ k) (lo : 11*k ≤ i) (hi : i ≤ 14*k) :
    Scale R (R^(36*k)) (R^(i+1)) (R^(36*k-2*i)) (R^gridPower k i) := by
  have pos : 0 < R := by omega
  refine ⟨rp,by positivity,by positivity,?_,?_,?_,?_⟩
  · rw [← pow_mul,← pow_add]
    apply Nat.pow_le_pow_right pos
    unfold gridPower
    omega
  · rw [← pow_mul]
    apply Nat.pow_le_pow_right pos
    unfold gridPower
    omega
  · apply (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right (R^17)
      (show 16 ≤ R^2 from Nat.pow_le_pow_left rp 2))).trans_lt
    simp only [← pow_add,← pow_mul]
    apply Nat.pow_lt_pow_right (by omega)
    unfold gridPower
    omega
  apply (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right (R^6)
    (show 2 ≤ R^1 by simp;omega))).trans_lt
  simp only [← pow_mul,← pow_add]
  apply Nat.pow_lt_pow_right (by omega)
  omega

lemma width_choice (R k i : ℕ) :
    R^widthPower k i = R^(i+1) ∨ R^widthPower k i = R^(36*k-2*i) := by
  unfold widthPower
  rcases le_total (i+1) (36*k-2*i) with h|h
  · exact .inl (by rw [min_eq_left h])
  · exact .inr (by rw [min_eq_right h])

lemma grid_cost (rp : 0 < R) (lo : 11*k ≤ i) :
    (R^gridPower k i)^2 ≤ R^(22*k+8) ∧
    R^gridPower k i*R^widthPower k i ≤ R^(22*k+8) := by
  rw [← pow_mul,← pow_add]
  constructor <;> apply Nat.pow_le_pow_right rp
  · unfold gridPower
    omega
  · unfold gridPower widthPower
    omega

lemma square_pow (j : ℕ) (h : 4 ≤ j) : j^2 ≤ 2^j := by
  induction j, h using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [pow_succ 2]
    nlinarith

lemma log_cost (big : 11*k+17 ≤ j) (lo : 11*k ≤ i) : j*gridPower k i+13 ≤ 2^j := by
  apply le_trans _ (square_pow j (by omega))
  have h : gridPower k i+13 ≤ j := by unfold gridPower;omega
  nlinarith [Nat.mul_le_mul_left j h]

lemma point_cost {Y W m : ℕ} (rp : 128 ≤ R) (ml : m+13 ≤ R)
    (yy : Y^2 ≤ R^(22*k+8)) (yw : Y*W ≤ R^(22*k+8)) :
    9*(2*R^2+1)*Y*(2*R)*(4*Y+(m+13)*W) ≤ R^(22*k+13) := by
  have t : 2*R^2+1 ≤ 3*R^2 := by nlinarith
  have g : Y*(4*Y+(m+13)*W) ≤ 2*R*R^(22*k+8) := by
    calc
      _ = 4*Y^2+(m+13)*(Y*W) := by ring
      _ ≤ R*R^(22*k+8)+R*R^(22*k+8) :=
        Nat.add_le_add (Nat.mul_le_mul (by omega) yy) (Nat.mul_le_mul ml yw)
      _ = _ := by ring
  calc
    _ = 18*R*(2*R^2+1)*(Y*(4*Y+(m+13)*W)) := by ring
    _ ≤ 18*R*(3*R^2)*(2*R*R^(22*k+8)) := Nat.mul_le_mul (Nat.mul_le_mul_left _ t) g
    _ = 108*R^(22*k+12) := by ring
    _ ≤ R*R^(22*k+12) := Nat.mul_le_mul_right _ (by omega)
    _ = _ := by rw [← pow_succ']

end PairBound
