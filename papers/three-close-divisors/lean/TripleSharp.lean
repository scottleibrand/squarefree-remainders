import TripleCapSum
import StefAtoms
namespace TripleEntropy
open Real StefWalk
noncomputable section

lemma entropyRatio {n k m : ℕ} (e : n = k+m) (hk : 0 < k) (hm : 0 < m)
    {p : ℝ} (hp : (k:ℝ)=n*p) :
    exp (n*entropy p) = (n:ℝ)^n * 2^k / ((k:ℝ)^k*(m:ℝ)^m) := by
  have hn : 0 < n := by omega
  have a : p=(k:ℝ)/n := (eq_div_iff (by positivity : (n:ℝ) ≠ 0)).mpr (by linarith)
  have b : 1-p=(m:ℝ)/n := (eq_div_iff (by positivity : (n:ℝ) ≠ 0)).mpr
    (by have s : (n:ℝ) = k + (m:ℝ) := by exact_mod_cast e
        linarith)
  have s : (n:ℝ) = k + (m:ℝ) := by exact_mod_cast e
  have u := congrArg (fun z : ℝ => z*log p) hp
  have v := congrArg (fun z : ℝ => z*log (1-p)) (show (m:ℝ)=n*(1-p) by linarith)
  have t := congrArg (fun z : ℝ => z*log 2) hp
  have id : (n:ℝ)*entropy p = -k*log p - m*log (1-p) + k*log 2 := by
    unfold entropy
    linarith only [u,v,t]
  rw [id,b,a,log_div (by positivity) (by positivity),log_div (by positivity) (by positivity)]
  apply log_injOn_pos (Set.mem_Ioi.mpr (exp_pos _)) (Set.mem_Ioi.mpr (by positivity))
  rw [log_exp,log_div (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_pow,log_pow,log_pow,log_pow]
  linarith only [congrArg (fun z : ℝ => z*log n) s]

lemma poissonRatio {n k m : ℕ} (e : n = k+m) (hk : 0 < k) (hm : 0 < m)
    {p : ℝ} (hp : (k:ℝ)=n*p) :
    mass n n * words n k = exp (n*entropy p) * mass k k * mass m m := by
  have hn : 0 < n := by omega
  have c : n.factorial = n.choose k * k.factorial * m.factorial := by
    rw [← Nat.choose_mul_factorial_mul_factorial (show k ≤ n by omega),show n-k=m by omega]
  rw [entropyRatio e hk hm hp]
  unfold mass words
  have a : (n:ℝ) = k + (m:ℝ) := by exact_mod_cast e
  rw [show -(n:ℝ) = -k + -m by linarith,exp_add]
  field_simp
  rw [c]
  push_cast
  ring

theorem logGain {n k : ℕ} (hk : 0 < k) (kn : k < n)
    {p q : ℝ} (hp : (k:ℝ)=n*p) (lo : 4/7 ≤ p) (hi : p ≤ 2/3)
    (hq : 0 ≤ q)
    (l : (k:ℝ) ≤ q*(2*((n:ℝ)-k+1)))
    (r : 4*((n:ℝ)-k) ≤ 3*q*(k+1)) :
    (1-q) * capped n k * √(n:ℝ) ≤ (1+q)*4*exp 2*exp (n*entropy p) := by
  let m := n-k
  have hm : 0 < m := by unfold m;omega
  have hn : 0 < n := by omega
  have e : n=k+m := by unfold m;omega
  have a : (n:ℝ)=k+(m:ℝ) := by exact_mod_cast e
  have w : 0 ≤ words n k := by unfold words;positivity
  have j := poissonRatio e hk hm hp
  have b : (n:ℝ) ≤ 4*(√(k:ℝ)*√(m:ℝ)) := by
    rw [←sqrt_mul (by positivity)]
    have x : (n:ℝ) ≤ 4*k := by nlinarith
    have y : (n:ℝ) ≤ 4*m := by nlinarith
    nlinarith [mul_le_mul x y (by positivity) (by positivity),
      sq_sqrt (show 0 ≤ (k:ℝ)*m by positivity),sqrt_nonneg ((k:ℝ)*m)]
  have ub : mass k k * mass m m * n ≤ 4 := by
    have k0 : 0 ≤ mass k k := by unfold mass;positivity
    have m0 : 0 ≤ mass m m := by unfold mass;positivity
    have w1 := mul_le_mul (atom_upper (Nat.cast_nonneg k) k)
      (atom_upper (Nat.cast_nonneg m) m) (by positivity) (by norm_num)
    linarith only [w1,mul_le_mul_of_nonneg_left b (mul_nonneg k0 m0)]
  have low := atom_lower hn le_rfl (by linarith)
  have bound : words n k * √(n:ℝ) ≤ 4*exp 2*exp (n*entropy p) := by
    rw [show 4*exp 2*exp (n*entropy p) = 4*exp (n*entropy p)/exp (-2) by rw [exp_neg];field_simp]
    rw [le_div_iff₀ (exp_pos _)]
    apply (mul_le_mul_of_nonneg_left low (by positivity : 0 ≤ words n k * √(n:ℝ))).trans
    calc
      _ = (mass n n * words n k) * n := by
        linear_combination (mass n n * words n k) * (sq_sqrt (Nat.cast_nonneg n))
      _ ≤ _ := by rw [j];linarith only [mul_le_mul_of_nonneg_left ub (exp_pos (n*entropy p)).le]
  exact (mul_le_mul_of_nonneg_right (sharp n k kn.le q hq l r) (sqrt_nonneg _)).trans
    (by linarith only [mul_le_mul_of_nonneg_left bound (show 0 ≤ 1+q by positivity)])
end
end TripleEntropy
#print axioms TripleEntropy.logGain
