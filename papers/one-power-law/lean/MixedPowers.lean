import MixedMiddle
import TwinCosts

/-! Exact powers for every block scale from 1 to X, endpoints included. -/
namespace PairBound.Mixed
open Twins

variable {R k i j m s : ℕ}

def precision (k s : ℕ) := max ((s+1)/2) (s+6-18*k)
def width (k s : ℕ) := 24*k+6-precision k s

lemma split_sizes (rp : 32 ≤ R) (kp : 1 ≤ k) (a : i ≤ 21*k) (b : m ≤ 21*k)
    (lo : 24*k ≤ i+m) (scale : s ≤ 42*k) :
    Split R (R^i) (R^m) (R^(42*k)) (R^width k s) (R^precision k s) (R^s)
      (R^(24*k+6)) (R^(i+m-24*k)) (R^(i+m-20*k+8)) := by
  have pos : 0 < R := by omega
  have z := Twins.split_sizes rp kp a b lo
  unfold width precision
  refine ⟨by positivity,by positivity,by positivity,by positivity,by positivity,
    ?_,?_,?_,?_,?_,z.size,z.td,z.te,?_⟩
  · rw [← pow_add];congr 1;omega
  · exact pow_dvd_pow _ (by omega)
  · rw [← pow_mul];exact pow_dvd_pow _ (by omega)
  · rw [← pow_add];exact Nat.pow_le_pow_right pos (by omega)
  · rw [← pow_mul,← pow_add];exact Nat.pow_le_pow_right pos (by omega)
  simp only [← pow_mul,← pow_add]
  exact Nat.pow_le_pow_right pos (by omega)

lemma costs (rp : 5760 ≤ R) (kp : 1 ≤ k) (a : i ≤ 21*k) (b : m ≤ 21*k)
    (lo : 24*k ≤ i+m) (hi : i+m ≤ 30*k) (scale : s ≤ 42*k) :
    Costs R (R^(4200*k)) (R^i) (R^m) (R^(42*k)) (R^width k s) (R^precision k s) (R^s)
      (R^(24*k+6)) (R^(i+m-24*k)) (R^(i+m-20*k+8)) (R^(i+m-15*k+7)) (R^(24*k+22)) := by
  have pos : 0 < R := by omega
  have r : 32 ≤ R := by omega
  have p := split_sizes r kp a b lo scale
  refine ⟨p,(Twins.costs rp kp a b lo hi).cap,?_,Nat.pow_le_pow_right pos (by omega),?_,?_,?_⟩
  · apply (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by simp;omega : 2 ≤ R^1))).trans
    simp only [← pow_mul,← pow_add]
    exact Nat.pow_le_pow_right pos (by omega)
  · exact pay r (by rw [sq];exact Nat.mul_le_mul_right _ (by omega) : 2*R ≤ R^2) (by omega)
  · have e : R^(24*k+6)*R + R^precision k s ≤ R^(24*k+8) := by
      have d := (Nat.le_mul_of_pos_left _ p.ap).trans_eq p.prod
      have u := Nat.le_mul_of_pos_right (R^(24*k+6)) pos
      have t := Nat.mul_le_mul_right (R^(24*k+6)*R) (show 2 ≤ R by omega)
      apply le_trans _ (t.trans_eq (by rw [← pow_succ,← pow_succ']))
      omega
    apply (Nat.mul_le_mul_left (R^14) e).trans
    rw [← pow_add];exact Nat.pow_le_pow_right pos (by omega)
  by_cases big : 27*k ≤ i+m
  · exact Or.inl (det4_sizes rp big)
  refine Or.inr ⟨det6_sizes rp,?_,?_⟩
  · simp only [← pow_mul,← pow_add]
    exact Nat.pow_le_pow_right pos (by omega)
  have e : R*(2*R^(i+m-24*k)+1) ≤ R^(i+m-24*k+2) := by
    rw [show i+m-24*k+2 = i+m-24*k+1+1 by omega,pow_succ']
    apply Nat.mul_le_mul_left
    rw [pow_succ']
    have d : 0 < R^(i+m-24*k) := by positivity
    have t := Nat.mul_le_mul_right (R^(i+m-24*k)) (show 3 ≤ R by omega)
    omega
  exact pay r e (by omega)

end PairBound.Mixed
