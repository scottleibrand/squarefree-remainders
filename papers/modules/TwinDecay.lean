import TwinTail

/-! Absolute majorant for the tail of the double density. -/
namespace PairBound.Correlation
open Finset
open scoped Classical
noncomputable section

variable {P A B : Finset ℕ} {p n q r X h T : ℕ}
open Twins

variable {R k j : ℕ}

open Real

def decay (m : ℕ) := 1/(m:ℝ)^(8/7:ℝ)
def total : ℝ := ∑' n, decay n

lemma decay_pos (m : ℕ) : 0 ≤ decay m := by unfold decay; positivity
lemma total_bound (a : Primes P) : ∑ A ∈ P.powerset, decay (rad A) ≤ total := by
  have e : Summable decay := Real.summable_one_div_nat_rpow.mpr (by norm_num)
  rw [← sum_image a.inj]
  exact e.sum_le_tsum _ (fun n _ => decay_pos n)

lemma double_bound (a : Primes P) (T : ℕ) :
    ∑ z ∈ tail P T, decay (rad z.1)*decay (rad z.2) ≤ total^2 := by
  apply le_trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    (fun _ _ _ => mul_nonneg (decay_pos _) (decay_pos _)))
  rw [pairs,sum_product]
  simp only [← mul_sum,← sum_mul,← sq]
  exact pow_le_pow_left₀ (sum_nonneg fun _ _ => decay_pos _) (total_bound a) _

lemma prob_pos (A B : Finset ℕ) (h : ℕ) : 0 ≤ prob h A B := by
  unfold prob;split <;> positivity

lemma prob_le (a : Primes A) (b : Primes B) (hp : 0 < h) :
    prob h A B * ((rad A:ℝ) * rad B)^2 ≤ h := by
  unfold prob
  split
  next v =>
    have d : (rad (A ∩ B))^2 ∣ h := (a.sub inter_subset_left).squares.mpr v
    have l := Nat.le_of_dvd hp d
    have eq : (rad A:ℝ)*rad B = (rad (A ∪ B):ℝ)*rad (A ∩ B) := by
      exact_mod_cast (prod_union_inter (s₁:=A) (s₂:=B) (f:=fun p => p)).symm
    have up := (a.union b).pos
    rw [eq,mul_pow,← mul_assoc,inv_mul_cancel₀ (by positivity),one_mul]
    exact_mod_cast l
  rw [zero_mul];positivity

lemma cutoff (pos : 0 < R) (low : R^(21*k) < q*r) :
    (R:ℝ)^(18*k) ≤ ((q:ℝ)*r)^(6/7:ℝ) := by
  have u : (R:ℝ)^(21*k) ≤ (q:ℝ)*r := by exact_mod_cast low.le
  apply le_trans _ (rpow_le_rpow (by positivity) u (by norm_num : (0:ℝ) ≤ 6/7))
  rw [← rpow_natCast_mul (by positivity),show ((↑(21*k:ℕ):ℝ))*(6/7) = ↑(18*k:ℕ)
    by push_cast;ring,rpow_natCast]

lemma scale_bound {y : ℝ} (rp : 0 < R) (low : R^(21*k) < q*r) (yp : 0 ≤ y)
    (high : y*((q:ℝ)*r)^2 ≤ (R:ℝ)^(42*k+1)) :
    y ≤ (R:ℝ)^(24*k+1) * (decay q*decay r) := by
  have z : 0 < (q:ℝ)*r := by exact_mod_cast (lt_trans (by positivity) low : 0 < q*r)
  unfold decay
  rw [div_mul_div_comm,one_mul,← Real.mul_rpow (by positivity) (by positivity),
    ← mul_div_assoc,mul_one,le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (R:ℝ)^(18*k))
  rw [← pow_add,show 24*k+1+18*k = 42*k+1 by omega]
  apply le_trans _ high
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ yp
  apply (mul_le_mul_of_nonneg_left (cutoff rp low) (by positivity :
    0 ≤ ((q:ℝ)*r)^(8/7:ℝ))).trans
  rw [← Real.rpow_add z,show (8/7:ℝ)+6/7 = (↑(2:ℕ):ℝ) by norm_num,rpow_natCast]

end
end PairBound.Correlation
