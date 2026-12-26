import DyadicLedger

/-! A missing top exponent has the full binomial weight up to a small error averaged over the input. -/
namespace DyadicEdge
open BinaryLayer hiding block
open Finset Representation Spread PowerStatement JointStatement
open ScreenStatement DyadicStatement Filter
open scoped Classical
noncomputable section
variable {h k B i j n t a r m T : ℕ} {s : Finset ℕ} {η δ : ℝ}

def shortfall (h r i : ℕ) :=
  ∑ a ∈ starts h i, ((h.choose r:ℝ) - a.choose r)

lemma pay (h : ℕ) (f : ℕ → ℝ) :
    ∑ i ∈ range (2^h), ∑ a ∈ starts h i, f a = ∑ a ∈ range (h+1), (2:ℝ)^a * f a := by
  unfold starts
  simp_rw [sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro a ha
  have p : ((range (2^h)).filter fun i => i < 2^a) = range (2^a) := by
    ext i
    rw [mem_filter,mem_range,mem_range,and_iff_right_of_imp]
    exact fun m => m.trans_le (Nat.pow_le_pow_right (by decide) (by have := mem_range.mp ha;omega))
  rw [← sum_filter,p,sum_scale,size,card_range,Nat.cast_pow,Nat.cast_ofNat]

lemma defect (h r : ℕ) :
    ∑ a ∈ range (h+1), (2:ℝ)^a * (((h.choose (r+1)):ℝ) - a.choose (r+1)) ≤
       (2:ℝ)^(h+1)*((h-1).choose r:ℝ) := by
  induction h with
  | zero =>
    simp only [Nat.zero_add,sum_range_one,sub_self,mul_zero]
    positivity
  | succ h ih =>
    rw [sum_range_succ,sub_self,mul_zero,add_zero]
    have eq (a : ℕ) : (2:ℝ)^a * (((h+1).choose (r+1):ℝ) - a.choose (r+1)) =
        (2:ℝ)^a * ((h.choose (r+1):ℝ) - a.choose (r+1)) + (2:ℝ)^a * h.choose r := by
      rw [Nat.choose_succ_succ,Nat.cast_add];ring
    have w : (∑ a ∈ range (h+1), (2:ℝ)^a) ≤ 2^(h+1) := by
      have g := geom_sum_mul (2:ℝ) (h+1)
      linarith
    have a : ((h-1).choose r:ℝ) ≤ h.choose r := by
      exact_mod_cast Nat.choose_le_choose r (show h-1 ≤ h by omega)
    simp_rw [eq]
    rw [sum_add_distrib,← sum_mul,Nat.succ_sub_one]
    refine (add_le_add (ih.trans (mul_le_mul_of_nonneg_left a (by positivity)))
      (mul_le_mul_of_nonneg_right w (by positivity))).trans_eq ?_
    rw [pow_succ _ (h+1)]
    ring

lemma missing_sum (hp : 0 < h) (rp : 0 < r) :
    ∑ i ∈ range (2^h), shortfall h r i ≤ (2:ℝ)^(h+1) * h.choose r * r / h := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero rp.ne'
  unfold shortfall
  rw [pay]
  refine (defect h m).trans_eq ?_
  rw [eq_div_iff (by positivity)]
  have e : ((h-1).choose m:ℝ) * h = (h.choose (m+1):ℝ) * (m.succ:ℝ) := by
    exact_mod_cast (show (h-1).choose m * h = h.choose (m+1) * m.succ from by
      obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
      rw [Nat.succ_sub_one,Nat.mul_comm]
      exact Nat.add_one_mul_choose_eq j m)
  linear_combination (2:ℝ)^(h+1)*e

#print axioms missing_sum

end
end DyadicEdge
