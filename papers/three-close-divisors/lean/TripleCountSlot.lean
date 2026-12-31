import TripleCentre
namespace TripleCount
open Real TripleEntropy Set
noncomputable section
variable {v t : ℝ} {K : ℕ}

def slot (v t : ℝ) (K : ℕ) := countAt t K - (bendIndex v K + 1)
def near (v t : ℝ) (K : ℕ) := centre v*t ≤ K ∧ (K:ℝ) ≤ centre v*t + 4*√t

theorem slotBounds (hv : v ∈ Ioo (1/log 3) 1) (eq : equation v = 0)
    (ht : 14400 ≤ t) (h : near v t K) :
    0 < K ∧ 0 < bendIndex v K ∧ bendIndex v K + (slot v t K + 1) = countAt t K ∧
    t/5 ≤ slot v t K ∧ (countAt t K : ℝ) ≤ 2*t ∧
    |log 3 * countAt t K - (t + log (3/2)*K)| ≤ log 3 := by
  obtain ⟨_,pc,uc⟩ := centreRange hv eq
  have g := gp0
  have pt : 0 < t := by linarith
  have hk : 0 < K := by exact_mod_cast (mul_pos pc pt).trans_le h.1
  have sq : 120 ≤ √t := by rw [le_sqrt (by norm_num) pt.le];norm_num;linarith
  have uk : (K:ℝ) ≤ t/3 := by
    linarith only [h.2,mul_le_mul_of_nonneg_right uc pt.le,
      mul_le_mul_of_nonneg_right sq (sqrt_nonneg t),sq_sqrt pt.le]
  obtain ⟨lo,up⟩ := hingeRange hv
  have a : 1 ≤ (K:ℝ)/hinge v := by
    have l : (1:ℝ) ≤ K := by exact_mod_cast hk
    rw [le_div_iff₀ (by linarith : 0 < hinge v)]
    linarith
  have r : 0 < bendIndex v K := Nat.floor_pos.mpr a
  have u : (bendIndex v K:ℝ) ≤ 2*K := by exact_mod_cast (bendRound hv K).1
  obtain ⟨b,c⟩ := countRound pt.le K
  unfold countLine at b c
  rw [le_div_iff₀ g] at b
  rw [div_lt_iff₀ g] at c
  have p : 0 < log (3/2) := by linarith [logSpacing.1]
  have low : 9/10*t - 1 ≤ countAt t K := by
    linarith only [c,mul_le_mul_of_nonneg_left log_three_lt_d9.le
      (show (0:ℝ) ≤ countAt t K+1 by positivity),mul_nonneg p.le (Nat.cast_nonneg (α:=ℝ) K),pt]
  have nat : bendIndex v K+1 ≤ countAt t K := by
    exact_mod_cast (show (bendIndex v K:ℝ)+1 ≤ countAt t K by linarith)
  refine ⟨hk,r,by unfold slot;omega,?_,?_,?_⟩
  · rw [slot,Nat.cast_sub nat,Nat.cast_add,Nat.cast_one]
    linarith
  · linarith only [b,mul_le_mul_of_nonneg_right logSpacing.2 (Nat.cast_nonneg (α:=ℝ) K),
      mul_le_mul_of_nonneg_right log_three_lt_d9.le (Nat.cast_nonneg (α:=ℝ) K),
      mul_le_mul_of_nonneg_right log_three_gt_d9.le (Nat.cast_nonneg (α:=ℝ) (countAt t K)),uk,pt]
  · rw [abs_le];constructor <;> linarith
end
end TripleCount
#print axioms TripleCount.slotBounds
