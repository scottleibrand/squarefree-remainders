import ModBins
import PairUniform

/-! Geometric sizes for the 3/5 bound. The two savings balance:
Y²A costs at most R^(18k+10), and the area is below A³. -/
namespace PairBound

def rounds (k : ℕ) := (72*k+1)*15+1

structure Strong (k j R : ℕ) : Prop extends Ready k j R where
  extra : rounds k+1 ≤ j

lemma strong (k : ℕ) : ∀ᶠ j : ℕ in Filter.atTop, Strong k j (2^j) := by
  filter_upwards [ready k, Filter.eventually_ge_atTop (rounds k+1)] with j s h
  exact ⟨s,h⟩

namespace Modular

def gridExp (k i : ℕ) := (27*k-i+1)/2+4
def auxExp (k i : ℕ) := i-9*k+1
def codeExp (k i : ℕ) := 15*k-i+2

variable {R k j i : ℕ}

theorem scale (rp : 4 ≤ R) (kp : 2 ≤ k) (lo : 9*k ≤ i) (hi : i ≤ 12*k) :
    Scale R (R^(30*k)) (R^(i+1)) (R^(30*k-2*i)) (R^gridExp k i) := by
  have pos : 0 < R := by omega
  refine ⟨rp,by positivity,by positivity,?_,?_,?_,?_⟩
  · rw [← pow_mul,← pow_add]
    apply Nat.pow_le_pow_right pos
    unfold gridExp
    omega
  · rw [← pow_mul]
    apply Nat.pow_le_pow_right pos
    unfold gridExp
    omega
  · apply (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right (R^17)
      (show 16 ≤ R^2 from Nat.pow_le_pow_left rp 2))).trans_lt
    simp only [← pow_add,← pow_mul]
    apply Nat.pow_lt_pow_right (by omega)
    unfold gridExp
    omega
  apply (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right (R^6)
    (show 2 ≤ R^1 by simp;omega))).trans_lt
  simp only [← pow_mul,← pow_add]
  apply Nat.pow_lt_pow_right (by omega)
  omega

theorem parameters (s : Strong k j R) (kp : 2 ≤ k) (lo : 9*k ≤ i) (hi : i ≤ 12*k) :
    Parameters R (R^(30*k)) (R^(i+1)) (R^(30*k-2*i)) (R^codeExp k i) (R^i)
      (R^gridExp k i) (R^(72*k+1)) (R^auxExp k i) (R^(auxExp k i+1)) (rounds k) := by
  have big := s.large
  have rp : 0 < R := by omega
  have z (a : ℕ) (ha : a ≤ 36*k) : 2*(R^a)^2 ≤ R^(72*k+1) := by
    rw [show 72*k+1 = 36*k*2+1 by omega]
    exact wedge_power (by omega) ha
  refine ⟨scale (by omega) kp lo hi,by positivity,by rw [pow_succ'],?_,
    z _ (by omega),z _ (by omega),Nat.le_self_pow (by omega) _,s.tau,?_,by positivity,?_,?_⟩
  · rw [mul_pow]
    apply (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (by norm_num;omega : 2^3 ≤ R^1))).trans
    simp only [← pow_add,← pow_mul]
    apply Nat.pow_le_pow_right rp
    unfold codeExp
    omega
  · apply (Nat.mul_le_mul_right _ (by simp;omega : 3 ≤ R^1)).trans
    simp only [← pow_add,← pow_mul]
    apply Nat.pow_le_pow_right rp
    unfold auxExp gridExp
    omega
  · rw [pow_succ' R]
    exact Nat.mul_le_mul_right _ ((Nat.pow_le_pow_right (by decide : 0 < 2)
      s.extra).trans_eq s.power.symm)
  · have aa : R ≤ R^auxExp k i := Nat.le_self_pow (by unfold auxExp;omega) _
    apply le_trans _ (Nat.pow_le_pow_left aa _)
    apply (Nat.mul_le_mul_right _ (by simp;omega : 3 ≤ R^1)).trans
    rw [← pow_mul,← pow_add,add_comm]
    exact le_rfl

end Modular
end PairBound
