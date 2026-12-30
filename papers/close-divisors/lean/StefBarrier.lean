import StefWalk
namespace StefWalk
open Real Finset Filter Topology
noncomputable section

theorem creditNN {b d t h : ℝ} (hb : 0 ≤ b) (ht : 0 ≤ t) (n : ℕ) :
    0 ≤ credit b d t h n := by
  cases n with
  | zero => simp [credit]
  | succ n =>
    rw [credit]
    split
    · unfold paid mass; positivity
    · exact le_rfl

/-- A survival estimate for every horizon without using optional stopping. -/
theorem barrier {b d t : ℝ} (hb : 0 ≤ b) (hb' : b ≤ 1)
    (hd : |d| ≤ 2) (ht : 0 ≤ t) (ht' : t ≤ 1/4)
    (n : ℕ) {h : ℝ} (hh : 0 ≤ h) :
    survival b d n h * (1-exp (-(n:ℝ)*cumul b d t)) ≤ 1-exp (-t*(h+6)) := by
  let K := cumul b d t
  have hk : 0 ≤ K := by
    unfold K cumul
    exact mul_nonneg hb (by linarith [add_one_le_exp (t*d)])
  have disc : 0 ≤ 1-exp (-K) := sub_nonneg.mpr (exp_le_one_iff.mpr (by linarith))
  induction n generalizing h with
  | zero =>
    simp only [Nat.cast_zero,neg_zero,zero_mul,exp_zero,sub_self,mul_zero]
    exact sub_nonneg.mpr (exp_le_one_iff.mpr (by nlinarith))
  | succ n ih =>
    let a := fun k => if step b d k ≤ h then survival b d n (h-step b d k) else 0
    let f := fun k => mass b k*a k
    let R := 1-exp (-((n+1:ℕ):ℝ)*K)
    have ri : R = (1-exp (-K)) + exp (-K)*(1-exp (-(n:ℝ)*K)) := by
      unfold R;push_cast
      rw [show -((n:ℝ)+1)*K = -K + -(n:ℝ)*K by ring,exp_add]
      ring
    have bd (k) : 0 ≤ a k ∧ a k ≤ 1 := by
      unfold a
      split
      · exact bounds hb d n _
      · norm_num
    have summ : Summable f := by
      apply Summable.of_nonneg_of_le _ _ (law b).summable
      · exact fun k => mul_nonneg (by unfold mass; positivity) (bd k).1
      · exact fun k => mul_le_of_le_one_right (by unfold mass; positivity) (bd k).2
    let c := credit b d t h
    have single (k) : f k * R ≤ mass b k - exp (-K)*paid b d t h k +
        exp (-K)*(c k-c (k+1)) := by
      have mp : 0 ≤ mass b k := by unfold mass;positivity
      by_cases ok : step b d k ≤ h
      · have az : a k = survival b d n (h-step b d k) := by simp [a,ok]
        have cz : c (k+1) = 0 := by simp [c,credit,not_lt.mpr ok]
        have pe : paid b d t h k = mass b k * exp (-t*(h-step b d k+6)) := by
          unfold paid; congr 2; ring
        have aux : a k * (1-exp (-(n:ℝ)*K)) ≤ 1-exp (-t*(h-step b d k+6)) := by
          rw [az];exact ih (sub_nonneg.mpr ok)
        have first := mul_le_mul_of_nonneg_left (bd k).2 (mul_nonneg mp disc)
        have second := mul_le_mul_of_nonneg_left aux (mul_nonneg mp (exp_pos (-K)).le)
        have third : 0 ≤ exp (-K)*c k := mul_nonneg (exp_pos _).le (creditNN hb ht k)
        unfold f
        rw [ri,pe,cz]
        linarith only [first,second,third]
      · have az : a k = 0 := by simp [a,ok]
        have ov := payExit hb hb' hd ht ht' hh k (lt_of_not_ge ok)
        have charge : paid b d t h k - mass b k ≤ c k - c (k+1) := ov
        unfold f;rw [az]
        linarith only [mul_nonneg mp disc,mul_le_mul_of_nonneg_left charge (exp_pos (-K)).le]
    have stop (j : ℕ) : ∑ k ∈ range j, f k*R ≤
        (∑ k ∈ range j, mass b k) - exp (-K)*(∑ k ∈ range j, paid b d t h k) := by
      apply (sum_le_sum (s:=range j) (fun k _ => single k)).trans
      rw [sum_add_distrib,sum_sub_distrib,← mul_sum,← mul_sum,sum_range_sub']
      have z : c 0 = 0 := rfl
      have cn : 0 ≤ c j := creditNN hb ht j
      rw [z]
      linarith [mul_nonneg (exp_pos (-K)).le cn]
    have lim := le_of_tendsto_of_tendsto' (summ.mul_right R).hasSum.tendsto_sum_nat
      ((law b).tendsto_sum_nat.sub ((mgf b d t h).tendsto_sum_nat.const_mul (exp (-K)))) stop
    rw [tsum_mul_right,← exp_add, show -K + (cumul b d t-t*(h+6)) = -t*(h+6) by unfold K;ring] at lim
    exact lim
end
end StefWalk
#print axioms StefWalk.barrier

namespace StefWalk
open Real
theorem quadratic (x : ℝ) (hx : |x| ≤ 1) :
    x^2/4 ≤ exp x-1-x := by
  have h := (abs_le.mp (Real.exp_bound hx (show 0 < 3 by decide))).1
  norm_num [Finset.sum_range_succ,Nat.factorial] at h
  have l : |x|^3 ≤ x^2 := by
    rw [pow_succ, sq_abs]
    exact mul_le_of_le_one_right (sq_nonneg _) hx
  linarith [sq_nonneg x]

theorem survival_bound {b d : ℝ} (hb : 1/2 ≤ b) (hb' : b ≤ 1)
    (hd : 1 ≤ |d|) (hd' : |d| ≤ 2)
    (n : ℕ) (hn : 0 < n) {h : ℝ} (hh : 0 ≤ h) :
    survival b d n h ≤ 33*(h+6)/√(n:ℝ) := by
  have n1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have r : 1 ≤ √(n:ℝ) := by simpa using Real.sqrt_le_sqrt n1
  let t : ℝ := 1/(4*√(n:ℝ))
  have ht : 0 < t := by unfold t; positivity
  have hu : t ≤ 1/4 := by unfold t; rw [div_le_iff₀ (by positivity)];linarith
  have bound : |t*d| ≤ 1 := by
    rw [abs_mul,abs_of_pos ht];nlinarith
  have low : t^2 ≤ (t*d)^2 := by
    rw [mul_pow]
    have a : (1:ℝ) ≤ d^2 := by nlinarith [sq_abs d]
    exact le_mul_of_one_le_right (sq_nonneg t) a
  have kc : t^2/8 ≤ cumul b d t := by
    unfold cumul
    nlinarith [quadratic _ bound, sq_nonneg t]
  have scale : (n:ℝ)*t^2 = 1/16 := by
    unfold t;rw [div_pow,mul_pow,Real.sq_sqrt (by positivity)]
    field_simp
    ring
  have rate : 1/128 ≤ (n:ℝ)*cumul b d t := by
    nlinarith [mul_le_mul_of_nonneg_left kc (show (0:ℝ) ≤ n by positivity)]
  have survive : 1/129 ≤ 1-exp (-(n:ℝ)*cumul b d t) := by
    rw [neg_mul,exp_neg,le_sub_comm,inv_eq_one_div,div_le_iff₀ (by positivity)]
    linarith [add_one_le_exp ((n:ℝ)*cumul b d t)]
  have bn : 0 ≤ b := by linarith
  have h1 := (mul_le_mul_of_nonneg_left survive (bounds bn d n h).1).trans
    (barrier bn hb' hd' ht.le hu n hh)
  have h2 : survival b d n h * (1/129) ≤ t*(h+6) := by
    linarith [add_one_le_exp (-t*(h+6))]
  unfold t at h2
  field_simp at h2
  rw [le_div_iff₀ (by positivity)]
  linarith
end StefWalk
#print axioms StefWalk.survival_bound
