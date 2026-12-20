import TwinMiddle
import PairUniform

/-! Power bookkeeping for the middle rectangles. Here R grows slowly,
X = R^(42k), M = R^(24k+6), and D E = R^(i+m). -/
namespace PairBound.Twins
open Binary Finset
open scoped Classical

variable {ι : Type} {p : ι → Point} {S T : Finset ι}
  {R X H D E Y M J Z n : ℕ} {h K N : ℤ} {A B F : Fn}
variable {k i j m w u : ℕ}

lemma pay {C c z : ℕ} (rp : 32 ≤ R) (small : C ≤ R^c)
    (enough : u+i+m+13+2*c ≤ z*2) :
    price R (R^i) (R^m) (R^u) C ≤ (R^z)^2 := by
  have pos : 0 < R := by omega
  have b : 4*R^2*R^i*R^m*R ≤ R^(4+i+m) := by
    calc
      _ = 4*R^3*(R^i*R^m) := by ring
      _ ≤ R^1*R^3*(R^i*R^m) := by gcongr; simp; omega
      _ = _ := by simp only [← pow_add];congr 1;omega
  have d : (2*R)^2*C ≤ R^4*R^c := by
    rw [show (2*R)^2 = 4*R^2 by ring,show R^4 = R^2*R^2 by ring]
    have t : 4 ≤ R^2 := le_trans (by omega) (Nat.le_self_pow (by decide : 2 ≠ 0) R)
    exact Nat.mul_le_mul (Nat.mul_le_mul_right _ t) small
  unfold price
  apply (Nat.mul_le_mul (Nat.mul_le_mul_left _ b) (Nat.pow_le_pow_left d 2)).trans
  simp only [← pow_mul,← pow_add]
  exact Nat.pow_le_pow_right pos (by omega)

lemma split_sizes (rp : 32 ≤ R) (kp : 1 ≤ k) (a : i ≤ 21*k) (b : m ≤ 21*k)
    (lo : 24*k ≤ i+m) :
    Partition R (R^i) (R^m) (R^(42*k)) (R^(24*k+6)) (R^(i+m-24*k)) (R^(i+m-20*k)) := by
  have pos : 0 < R := by omega
  have bound {e n : ℕ} (le : e+1 ≤ n) : 4*R^e ≤ R^n := by
    apply (Nat.mul_le_mul_right _ (by simp; omega : 4 ≤ R^1)).trans
    rw [← pow_add]
    exact Nat.pow_le_pow_right pos (by omega)
  refine ⟨by positivity,by positivity,Nat.pow_le_pow_right pos (by omega),?_,?_,
    bound (by omega),bound (by omega),?_⟩
  · rw [← pow_mul]
    exact Nat.pow_le_pow_right pos (by omega)
  · apply (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by simp;omega : 2 ≤ R^1))).trans
    simp only [← pow_add]
    exact Nat.pow_le_pow_right pos (by omega)
  simp only [← pow_mul,← pow_add]
  exact Nat.pow_le_pow_right pos (by omega)

lemma det4_sizes (rp : 5760 ≤ R) (lo : 27*k ≤ i+m) :
    short4 R (R^i) (R^m) (R^(42*k)) (R^(24*k+6)) := by
  unfold short4
  apply (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by simp;omega : 192 ≤ R^1))).trans_lt
  simp only [← pow_mul,← pow_add]
  exact Nat.pow_lt_pow_right (by omega) (by omega)

lemma det6_sizes (rp : 5760 ≤ R) :
    short6 R (R^(42*k)) (R^(24*k+6)) := by
  unfold short6
  apply (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by simpa using rp : 5760 ≤ R^1))).trans_lt
  simp only [← pow_mul,← pow_add]
  exact Nat.pow_lt_pow_right (by omega) (by omega)

lemma quartic_sizes (rp : 32 ≤ R) (lo : 24*k ≤ i+m) :
    (2*R^2*(R^(i+m-24*k))^3*R^(42*k))^2 ≤ (R^(i+m-15*k+2))^4*(R^i*R^m)^2 := by
  apply (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
    (Nat.mul_le_mul_right _ (by simp;omega : 2 ≤ R^1)))) 2).trans
  simp only [← pow_mul,← pow_add]
  exact Nat.pow_le_pow_right (by omega) (by omega)

end PairBound.Twins
