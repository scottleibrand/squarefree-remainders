import TripleBin

/-! Resolve the narrow transition at Q close to the fifth root of X.
The optimal column count for this particular family is 26. -/
namespace PairBound.Triple
open Finset
open scoped Classical

variable {S T : Finset ℕ} {a b c n n' q r t Q V U W R L Z H X M k j i d l : ℕ}

def width (k i : ℕ) := 3*i-(423*k+1)

structure Ready (k R : ℕ) : Prop where
  kp : 1 ≤ k
  large : (26:ℕ).factorial ≤ R
  tau : cap 13 (R^(709*k)) R

lemma Ready.big (s : Ready k R) : 5760 ≤ R :=
  le_trans (by decide) s.large

lemma Ready.pos (s : Ready k R) : 0 < R := lt_of_lt_of_le (by decide) s.big

lemma triple_high (rp : 2 ≤ R) (kp : 1 ≤ k) (lo : 137*k ≤ i) :
    R^(709*k) < (R^i)^6 := by
  rw [← pow_mul]
  exact Nat.pow_lt_pow_right rp (by omega)

lemma tuned (s : Ready k R) (lo : 423*k+1 ≤ 3*i) (hi : i ≤ 143*k) :
    Parameters (R^i) (R^(i+1)) (R^(709*k)) (R^width k i) (R^(709*k-2*i))
      (R^(709*k)) R 12 := by
  have big := s.big
  have rp := s.pos
  have kp := s.kp
  refine ⟨triple_high (by omega) kp (by omega),by positivity,
    Nat.pow_le_pow_right rp (by unfold width;omega),?_,?_,rp,by positivity,
    Nat.pow_le_pow_right rp (by unfold width;omega),Nat.pow_le_pow_right rp (by omega),s.tau⟩
  · rw [← pow_mul,← pow_add]
    exact Nat.pow_le_pow_right rp (by omega)
  change (26:ℕ).factorial*((R^width k i)^157 * (R^(709*k-2*i))^14) < _
  apply (Nat.mul_le_mul_right _ (show (26:ℕ).factorial ≤ R^1 by simpa using s.large)).trans_lt
  simp only [← pow_mul,← pow_add]
  exact Nat.pow_lt_pow_right (by omega) (by unfold width;omega)

theorem low (s : Ready k R) (lo : 137*k ≤ i) (hi : i ≤ 143*k) (f : Off (R^i) a b c)
    (size : ∀ n ∈ S, c < n ∧ n ≤ R^(709*k)) (hit : ∀ n ∈ S, triple (R^i) (R^(i+1)) a b c n) :
    S.card ≤ R^(423*k+7) := by
  have big := s.big
  have rp := s.pos
  have kp := s.kp
  by_cases enough : 423*k+1 ≤ 3*i
  · have t := tuned s enough hi
    have p : bill 13 R ≤ R^2 := by
      rw [bill,show (13+2)^2*(2*R) = 450*R by ring,sq]
      exact Nat.mul_le_mul_right _ (by omega)
    have l : R^(i+1)/R^width k i ≤ R^(i+1-width k i) := by
      apply Nat.div_le_of_le_mul
      rw [← pow_add]
      exact Nat.pow_le_pow_right rp (by omega)
    have e : R^(i+1)/R^width k i + 1 ≤ R^(i+1-width k i+1) := by
      rw [pow_succ' R (i+1-width k i)]
      have g := Nat.mul_le_mul_right (R^(i+1-width k i)) (show 2 ≤ R by omega)
      have z : 0 < R^(i+1-width k i) := by positivity
      omega
    apply (three f t size hit).trans
    apply (Nat.mul_le_mul p (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ e))).trans
    simp only [← pow_add]
    exact Nat.pow_le_pow_right rp (by unfold width;omega)
  apply (cheap f (triple_high (by omega) kp lo) (fun n hn => (size n hn).2) hit).trans
  rw [← pow_mul]
  exact Nat.pow_le_pow_right rp (by omega)

end PairBound.Triple
