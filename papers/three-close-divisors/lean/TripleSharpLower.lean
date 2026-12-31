import TripleSharp
namespace TripleEntropy
open Real Finset StefWalk
noncomputable section

/-- The unsoftened cap used in the upper comparison. -/
def hard (n k : ℕ) := ∑ j ∈ range (k+1), words n j

lemma oneTerm (n k : ℕ) : words n k ≤ hard n k := by
  exact single_le_sum (f:=words n) (fun _ _ => by unfold words; positivity)
    (mem_range.mpr (Nat.lt_succ_self k))

theorem reverseGain {n k : ℕ} (hk : 0 < k) (kn : k < n)
    {p : ℝ} (hp : (k:ℝ)=n*p) :
    exp (n*entropy p - 4) ≤ hard n k * √(n:ℝ) := by
  let m := n-k
  have hm : 0 < m := by unfold m;omega
  have hn : 0 < n := by omega
  have e : n=k+m := by unfold m;omega
  have a : (n:ℝ)=k+(m:ℝ) := by exact_mod_cast e
  have w : 0 ≤ words n k := by unfold words;positivity
  have j := poissonRatio e hk hm hp
  have b : √(k:ℝ)*√(m:ℝ) ≤ n := by
    rw [←sqrt_mul (by positivity)]
    nlinarith [sq_sqrt (show 0 ≤ (k:ℝ)*m by positivity),
      mul_nonneg (Nat.cast_nonneg (α:=ℝ) k) (Nat.cast_nonneg (α:=ℝ) m)]
  have lb : exp (-4) ≤ mass k k * mass m m * n := by
    have k0 : 0 ≤ mass k k := by unfold mass;positivity
    have m0 : 0 ≤ mass m m := by unfold mass;positivity
    have w1 := mul_le_mul (atom_lower hk le_rfl (by linarith))
      (atom_lower hm le_rfl (by linarith)) (exp_pos _).le (by positivity)
    rw [←exp_add,show (-2:ℝ)+ -2= -4 by norm_num] at w1
    linarith only [w1,mul_le_mul_of_nonneg_left b (mul_nonneg k0 m0)]
  calc
    _ = exp (n*entropy p) * exp (-4) := by rw [←exp_add];ring_nf
    _ ≤ exp (n*entropy p) * (mass k k * mass m m * n) :=
      mul_le_mul_of_nonneg_left lb (exp_pos _).le
    _ = (mass n n * words n k) * n := by rw [j]; ring
    _ = (mass n n * √(n:ℝ)) * (words n k * √(n:ℝ)) := by
      linear_combination -(mass n n * words n k) * (sq_sqrt (Nat.cast_nonneg n))
    _ ≤ 1*(hard n k*√(n:ℝ)) := mul_le_mul (atom_upper (Nat.cast_nonneg n) n)
      (mul_le_mul_of_nonneg_right (oneTerm n k) (sqrt_nonneg _)) (by positivity) (by norm_num)
    _ = _ := one_mul _

theorem hardWall {n k : ℕ} (hk : 0 < k) (kn : k < n)
    {p : ℝ} (hp : (k:ℝ)=n*p) :
    n*entropy p - log n/2 - 4 ≤ log (hard n k) := by
  have w := reverseGain hk kn hp
  have h : 0 < hard n k := pos_of_mul_pos_left ((exp_pos _).trans_le w) (sqrt_nonneg _)
  have hn : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have u := log_le_log (exp_pos _) w
  rw [log_exp,log_mul h.ne' (by positivity), log_sqrt hn.le] at u
  linarith
end
end TripleEntropy
#print axioms TripleEntropy.hardWall
