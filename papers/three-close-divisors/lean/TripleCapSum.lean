import Mathlib.Tactic.LinearCombination
import Entropy
import Mathlib.Data.Nat.Choose.Sum

namespace TripleEntropy
open Real Finset
noncomputable section

def words (n j : ℕ) : ℝ := n.choose j * (2:ℝ)^j
def term (n k j : ℕ) := words n j * min 1 (exp (log (3/2)*((k:ℝ)-j)))
def capped (n k : ℕ) := ∑ j ∈ range (n+1), term n k j

lemma tilt (n k : ℕ) {h : ℝ} (hh : h ∈ Set.Icc (0:ℝ) 1) :
    capped n k ≤ exp (n*slope h + h*log (3/2)*k) := by
  rw [exp_add,exp_nat_mul,slope,exp_log (by positivity),add_comm 1,add_pow, sum_mul]
  apply sum_le_sum
  intro j _
  let z := log (3/2)*((k:ℝ)-j)
  have ht : min 1 (exp z) ≤ exp (h*z) := by
    rcases le_total z 0 with a|a
    · exact (min_le_right _ _).trans (exp_le_exp.mpr (by nlinarith [hh.2]))
    exact (min_le_left _ _).trans (one_le_exp (mul_nonneg hh.1 a))
  refine (mul_le_mul_of_nonneg_left ht (by unfold words; positivity : 0 ≤ words n j)).trans_eq ?_
  rw [one_pow,mul_pow,←exp_nat_mul,show h*z = j*(-log (3/2)*h) + h*log (3/2)*k by
    unfold z;ring,exp_add]
  unfold words
  ring

theorem curvedBound (n k : ℕ) {p : ℝ} (lo : 4/7 ≤ p) (hi : p ≤ 2/3)
    (eq : (k:ℝ) = n*p) : capped n k ≤ exp (n*entropy p) := by
  have p0 : 0 < p := by linarith
  have p1 : p < 1 := by linarith
  apply (tilt n k ((admissible p0 p1).mpr ⟨lo,hi⟩)).trans_eq
  rw [eq,←curved p0 p1]
  congr 1
  ring

lemma step (n j : ℕ) (hj : j ≤ n) :
    words n (j+1) * (j+1:ℝ) = words n j * (2*((n:ℝ)-j)) := by
  have a := congrArg Nat.cast (α:=ℕ) (β:=ℝ) (Nat.choose_succ_right_eq n j)
  rw [Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_sub hj] at a
  unfold words
  rw [pow_succ]
  linear_combination 2 * (2:ℝ)^j * a

lemma leftTerm (n k j : ℕ) (hj : j ≤ k) : term n k j = words n j := by
  have w := one_le_exp (mul_nonneg cpos.le (sub_nonneg.mpr (show (j:ℝ) ≤ k by exact_mod_cast hj)))
  simp only [term,min_eq_left w,mul_one]

lemma rightTerm (n k j : ℕ) (hj : k ≤ j) :
    term n k j = words n j * exp (log (3/2)*((k:ℝ)-j)) := by
  have w := exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos cpos.le
    (sub_nonpos.mpr (show (k:ℝ) ≤ j by exact_mod_cast hj)))
  exact congrArg (words n j * ·) (min_eq_right w)

lemma summed (w : ℕ → ℝ) (k n : ℕ) (hk : k ≤ n) (q : ℝ) (hq : 0 ≤ q)
    (nn : ∀ j, 0 ≤ w j) (l : ∀ j < k, w j ≤ q*w (j+1))
    (r : ∀ j, k ≤ j → j < n → w (j+1) ≤ q*w j) :
    (1-q) * (∑ j ∈ range (n+1), w j) ≤ (1+q)*w k := by
  have left := sum_le_sum (s:=range k) (fun j hj => l j (mem_range.mp hj))
  rw [←mul_sum] at left
  have right := sum_le_sum (s:=range (n-k)) (fun j hj =>
    r (k+j) (by omega) (by have := mem_range.mp hj;omega))
  rw [←mul_sum] at right
  have a := mul_le_mul_of_nonneg_left (nn 0) hq
  have b := mul_le_mul_of_nonneg_left (nn (k+(n-k))) hq
  have e := sum_range_succ' w k
  rw [sum_range_succ] at e
  have f := sum_range_succ' (fun j => w (k+j)) (n-k)
  rw [sum_range_succ] at f
  simp only [Nat.add_zero,←Nat.add_assoc] at f
  rw [show n+1=k+(n-k+1) by omega,sum_range_add,sum_range_succ']
  simp only [Nat.add_zero,←Nat.add_assoc]
  linarith only [left,right,a,b,congrArg (fun x => q*x) e,congrArg (fun x => q*x) f]
end
end TripleEntropy
#print axioms TripleEntropy.curvedBound
#print axioms TripleEntropy.summed

namespace TripleEntropy
open Real

/-- Uniform on every closed subinterval of the active bend with q<1.
The exact cost of the capped sum is within (1+q)/(1-q) of a single term. -/
theorem sharp (n k : ℕ) (hk : k ≤ n) (q : ℝ) (hq : 0 ≤ q)
    (l : (k:ℝ) ≤ q*(2*((n:ℝ)-k+1)))
    (r : 4*((n:ℝ)-k) ≤ 3*q*(k+1)) :
    (1-q) * capped n k ≤ (1+q)*words n k := by
  rw [←leftTerm n k k le_rfl]
  apply summed _ k n hk q hq
  · intro j
    unfold term words
    positivity
  · intro j hj
    rw [leftTerm n k j hj.le,leftTerm n k (j+1) hj]
    have b : (j:ℝ)+1 ≤ k := by exact_mod_cast hj
    have z : (j:ℝ)+1 ≤ q*(2*((n:ℝ)-j)) := by nlinarith
    apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ)<j+1)
    rw [mul_assoc q,step n j (by omega)]
    nlinarith only [mul_le_mul_of_nonneg_left z (by unfold words; positivity : 0 ≤ words n j)]
  · intro j kj jn
    rw [rightTerm n k _ (by omega),rightTerm n k _ kj,Nat.cast_add,Nat.cast_one,
      show log (3/2)*((k:ℝ)-(j+1)) = log (3/2)*((k:ℝ)-j)-log (3/2) by ring,
      exp_sub,exp_log (by norm_num : (0:ℝ)<3/2)]
    have b : (k:ℝ) ≤ j := by exact_mod_cast kj
    have z : 4*((n:ℝ)-j) ≤ 3*q*(j+1) := by nlinarith
    have g : 2*words n (j+1) ≤ 3*q*words n j := by
      apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ)<j+1)
      rw [mul_assoc 2,step n j jn.le]
      nlinarith only [mul_le_mul_of_nonneg_left z (by unfold words; positivity : 0 ≤ words n j)]
    linarith only [mul_le_mul_of_nonneg_right g (exp_pos (log (3/2)*((k:ℝ)-j))).le]
end TripleEntropy
#print axioms TripleEntropy.sharp
