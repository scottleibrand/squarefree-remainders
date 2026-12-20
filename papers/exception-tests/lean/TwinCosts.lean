import TwinPowers

/-! The 4/7 exponent in the critical range. -/
namespace PairBound.Twins
open Binary Finset
open scoped Classical

variable {ι : Type} {p : ι → Point} {S T : Finset ι}
  {R X H D E Y M J Z n : ℕ} {h K N : ℤ} {A B F : Fn}
variable {k i j m w u : ℕ}

lemma costs (rp : 5760 ≤ R) (kp : 1 ≤ k) (a : i ≤ 21*k) (b : m ≤ 21*k)
    (lo : 24*k ≤ i+m) (hi : i+m ≤ 30*k) :
    Costs R (R^(4200*k)) (R^i) (R^m) (R^(42*k)) (R^(24*k+6)) (R^(i+m-24*k))
      (R^(i+m-20*k)) (R^(i+m-15*k+2)) (R^(24*k+22)) := by
  have pos : 0 < R := by omega
  have r : 32 ≤ R := by omega
  refine ⟨split_sizes r kp a b lo,?_,?_,Nat.pow_le_pow_right pos (by omega),?_,?_,?_⟩
  · apply (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (by simp;omega : 4 ≤ R^1)))).trans
    simp only [← pow_add]
    exact Nat.pow_le_pow_right pos (by omega)
  · apply (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by simp;omega : 2 ≤ R^1))).trans
    simp only [← pow_add]
    exact Nat.pow_le_pow_right pos (by omega)
  · exact pay r (by rw [sq];exact Nat.mul_le_mul_right _ (by omega) : 2*R ≤ R^2) (by omega)
  · have e : R^(24*k+6)*R + 1 ≤ R^(24*k+8) := by
      rw [← pow_succ,show 24*k+8 = 24*k+6+1+1 by omega,pow_succ' R (24*k+6+1)]
      have d : 0 < R^(24*k+6+1) := by positivity
      have t := Nat.mul_le_mul_right (R^(24*k+6+1)) (show 2 ≤ R by omega)
      omega
    apply (Nat.mul_le_mul_left (R^14) e).trans
    rw [← pow_add];exact Nat.pow_le_pow_right pos (by omega)
  by_cases big : 27*k ≤ i+m
  · exact Or.inl (det4_sizes rp big)
  refine Or.inr ⟨det6_sizes rp,quartic_sizes r lo,?_⟩
  have e : 2*R^(i+m-24*k)+1 ≤ R^(i+m-24*k+1) := by
    rw [pow_succ']
    have d : 0 < R^(i+m-24*k) := by positivity
    have t := Nat.mul_le_mul_right (R^(i+m-24*k)) (show 3 ≤ R by omega)
    omega
  exact pay r e (by omega)

theorem critical (rp : 5760 ≤ R) (kp : 1 ≤ k) (a : i ≤ 21*k) (b : m ≤ 21*k)
    (lo : 24*k ≤ i+m) (hi : i+m ≤ 30*k) (bu : Budget R J (R^(4200*k)) Y)
    (data : Data p S R J (R^(4200*k)) Y h)
    (ar : ∀ q ∈ S, Range (R^i) (R^m) R (R^(42*k)) (p q)) :
    S.card ≤ R^(24*k+23) := by
  apply (middle bu data ar (costs rp kp a b lo hi)).trans
  rw [show 24*k+23 = 24*k+22+1 by omega,pow_succ' R (24*k+22)]
  exact Nat.mul_le_mul_right _ (by omega)

end PairBound.Twins
