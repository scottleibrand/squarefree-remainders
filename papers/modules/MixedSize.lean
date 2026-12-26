import MixedZero
import MixedLink

/-! Size from two independent real inequalities. A large intercept
can cancel the main term in one of them, but not in both. -/
namespace PairBound.Mixed

variable {B A R U V H P m Z : ℕ}

lemma combine (rp : 16 ≤ R) (sm : m ≤ 3)
    (one : B*P ≤ U + 4*R^2*(A*P)) (two : B*P ≤ 4*R*(U+V))
    (bu : B^m*U ≤ H) (av : A^m*V ≤ H) :
    B^(m+1)*P ≤ R^11*H := by
  have pos : 0 < R := by omega
  by_cases e : B ≤ 8*R^2*A
  · have w : B^m*V ≤ R^9*H := by
      have p : (8*R^2)^m ≤ R^9 := by
        apply (Nat.pow_le_pow_right (by positivity : 0 < 8*R^2) sm).trans
        calc
          _ ≤ (R*R^2)^3 := Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (by omega)) _
          _ = _ := by ring
      apply (Nat.mul_le_mul_right V (Nat.pow_le_pow_left e m)).trans
      rw [mul_pow,mul_assoc]
      exact Nat.mul_le_mul p av
    have z : B^m*(U+V) ≤ 2*(R^9*H) := by
      rw [mul_add,two_mul]
      exact Nat.add_le_add (bu.trans (Nat.le_mul_of_pos_left _ (by positivity))) w
    calc
      _ = B^m*(B*P) := by ring
      _ ≤ B^m*(4*R*(U+V)) := Nat.mul_le_mul_left _ two
      _ = 4*R*(B^m*(U+V)) := by ring
      _ ≤ 4*R*(2*(R^9*H)) := Nat.mul_le_mul_left _ z
      _ = 8*(R^10*H) := by ring
      _ ≤ R*(R^10*H) := Nat.mul_le_mul_right _ (by omega)
      _ = _ := by ring
  have z : 2*(4*R^2*(A*P)) ≤ B*P := by
    convert Nat.mul_le_mul_right P (le_of_not_ge e) using 1
    ring
  have w : B*P ≤ 2*U := by omega
  calc
    _ = B^m*(B*P) := by ring
    _ ≤ B^m*(2*U) := Nat.mul_le_mul_left _ w
    _ = 2*(B^m*U) := by ring
    _ ≤ R^11*H := Nat.mul_le_mul (le_trans (by omega) (Nat.le_self_pow (by decide : 11 ≠ 0) R)) bu

lemma product (mp : 0 < m) (u : A^m ≤ H) (v : B^m ≤ H) (cap : H^2 ≤ Z^m) :
    A*B ≤ Z := by
  apply (Nat.pow_le_pow_iff_left mp.ne').mp
  rw [mul_pow]
  exact (Nat.mul_le_mul u v).trans (by rw [← sq];exact cap)

end PairBound.Mixed
