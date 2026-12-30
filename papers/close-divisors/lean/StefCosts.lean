import StefReward
import Mathlib.Analysis.PSeries
namespace StefPrime
open Real Finset StefGrid Filter
open scoped Classical
noncomputable section

def prob (n : ℕ) := StefGrid.path n 0 0
lemma pr (n) : 0 < prob n := (path_bds _ _ _).1

lemma pr_sum : Summable prob := by
  obtain ⟨C,_,h⟩ := decay_verified
  have a := (Real.summable_one_div_nat_rpow.mpr (show (1:ℝ) < 3/2 by norm_num)).mul_left C
  apply Summable.of_norm_bounded_eventually a
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [h] with n hn
  rw [Real.norm_eq_abs,abs_of_pos (pr _),← mul_div_assoc,mul_one]
  exact hn

def pow3 (n : ℕ) := (n:ℝ)^((3:ℝ)/2)

lemma double_bd {C : ℝ} {n m : ℕ} (_hc : 0 < C) (hm : 0 < m)
    (h : n ≤ 2*m) (e : prob m ≤ C/pow3 m) :
    prob m * pow3 n ≤ 4*C := by
  have w : (n:ℝ) ≤ 2*m := by exact_mod_cast h
  have a : pow3 n ≤ 4*pow3 m := by
    apply (rpow_le_rpow (by positivity) w (by norm_num : (0:ℝ) ≤ 3/2)).trans
    rw [mul_rpow (by norm_num : (0:ℝ)≤2) (by positivity)]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply le_trans (b:=(2:ℝ)^((2:ℕ):ℝ))
    · apply rpow_le_rpow_of_exponent_le <;> norm_num
    · norm_num
  have b := (le_div_iff₀ (by unfold pow3;positivity : 0 < pow3 m)).mp e
  nlinarith [mul_le_mul_of_nonneg_left a (pr m).le]

lemma first_cost : ∃ D : ℝ, 0 < D ∧ ∀ᶠ n : ℕ in atTop,
    (∑ c ∈ pool n (endpt n), weight c n * cost c n) * pow3 n ≤ D := by
  obtain ⟨C,hc,h⟩ := decay_verified
  obtain ⟨N,hN⟩ := eventually_atTop.1 h
  let P := ∑' i, prob i
  have hp : 0 < P := (pr 0).trans_le (pr_sum.le_tsum 0 fun i _ => (pr i).le)
  refine ⟨exp 1 * (4*C*(P+P)),by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (2*N+6)] with n hn
  simp only [cost,mul_sum]
  rw [sum_comm,sum_mul]
  have b (i : ℕ) (hi : i ∈ range n) :
      (∑ c ∈ pool n (endpt n), weight c n * exp (pos c (i+1))) * pow3 n ≤
      exp 1 * (4*C*(prob (i+1)+prob (n-(i+1)))) := by
    have a := mem_range.mp hi
    apply le_trans (mul_le_mul_of_nonneg_right
      (split_bound (n:=n) (j:=i+1) (r:=n-(i+1)) (by omega) (by omega))
      (by unfold pow3;positivity))
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
    change prob (i+1)*prob (n-(i+1))*pow3 n ≤ _
    rcases le_total n (2*(i+1)) with e|e
    · have v := double_bd hc (by omega) e (hN _ (by omega))
      nlinarith only [mul_le_mul_of_nonneg_right v (pr (n-(i+1))).le,
        mul_pos hc (pr (i+1))]
    · have v := double_bd (m:=n-(i+1)) (n:=n) hc (by omega) (by omega) (hN _ (by omega))
      nlinarith only [mul_le_mul_of_nonneg_right v (pr (i+1)).le,
        mul_pos hc (pr (n-(i+1)))]
  apply (sum_le_sum b).trans
  rw [← mul_sum,← mul_sum,sum_add_distrib]
  have aux (f : ℕ → ℕ) (inj : Set.InjOn f (range n)) : ∑ i ∈ range n, prob (f i) ≤ P := by
    rw [← sum_image inj]; exact pr_sum.sum_le_tsum _ (fun i _ => (pr i).le)
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply add_le_add
  · exact aux (fun i => i+1) fun _ _ _ _ h => Nat.succ.inj h
  · apply aux (fun i => n-(i+1))
    intro i hi j hj h
    have := mem_range.mp hi
    have := mem_range.mp hj
    dsimp at h;omega

#print axioms first_cost
end
end StefPrime
