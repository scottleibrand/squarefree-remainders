import DyadicPeriods

/-! Geometric weights come from partitioning a binary interval by its first nonzero bit. -/
namespace DyadicEdge
open BinaryLayer hiding block
open Finset Representation Spread PowerStatement JointStatement
open ScreenStatement DyadicStatement DyadicLaw TerminalStatement
open Filter
open scoped Topology
open scoped Classical
noncomputable section
variable {h k B i j n t a r m T : ℕ} {s : Finset ℕ} {η δ : ℝ}
variable {f : ℝ → ℝ} {L : ℝ} {x y : ℕ}

def box (h : ℕ) (g : ℕ → ℝ) := (∑ i ∈ range (2^h), g i)/(2:ℝ)^h

lemma split (l : m ≤ h) (g : ℕ → ℝ) :
    ∑ i ∈ range (2^h), g i =
      (∑ i ∈ range (2^(h-m)), g i) +
      ∑ j ∈ range m, ∑ i ∈ range (2^(h-(j+1))), g (2^(h-(j+1))+i) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have z : (2:ℕ)^(h-m) = 2^(h-(m+1)) + 2^(h-(m+1)) := by
      rw [show h-m=h-(m+1)+1 by omega,pow_succ,Nat.mul_two]
    rw [ih (by omega),z,sum_range_add,sum_range_succ]
    ring

lemma upper_box (cy : cycle B T) (ok : good f L) (l : m ≤ h) (r : ℕ) :
    |box h (fun i => f (guess B T h r i)) - upperModel B T r m f| ≤
      1/(2:ℝ)^m + m * (modulus B:ℝ)/2^h := by
  let g := fun i => f (guess B T h r i)
  have b (i : ℕ) (li : i < 2^(h-m)) : 0 ≤ g i ∧ g i ≤ 1 := by
    have y := guess_range cy.1 (li.trans_le (Nat.pow_le_pow_right (by decide)
      (show h-m ≤ h by omega))) B r
    exact ok.2.1 _ y.1 y.2
  have last := interval_sum (2^(h-m)) b
  have last' : |(∑ i ∈ range (2^(h-m)), g i)/(2:ℝ)^h| ≤ 1/2^m := by
    rw [abs_of_nonneg (div_nonneg last.1 (by positivity)),div_le_div_iff₀ (by positivity)
       (by positivity)]
    refine (mul_le_mul_of_nonneg_right last.2 (by positivity : 0 ≤ (2:ℝ)^m)).trans_eq ?_
    rw [Nat.cast_pow,Nat.cast_ofNat,← pow_add,Nat.sub_add_cancel l,one_mul]
  change |box h g - _| ≤ _
  rw [box,split l,add_div,add_sub_assoc]
  refine (abs_add_le ..).trans (add_le_add last' ?_)
  rw [sum_div,upperModel,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs ..).trans ?_
  have per (j : ℕ) (hj : j ∈ range m) :
      |(∑ i ∈ range (2^(h-(j+1))), g (2^(h-(j+1))+i))/(2:ℝ)^h -
        atLength B T r (j+1) f / 2^(j+1)| ≤ (modulus B:ℝ)/2^h := by
    have e : h = h-(j+1)+(j+1) := by have := mem_range.mp hj;omega
    have p := upper_cost cy ok e (by omega) r
    have z : atLength B T r (j+1) f / 2^(j+1) =
        (2:ℝ)^(h-(j+1))*atLength B T r (j+1) f / 2^h := by
      rw [div_eq_div_iff (by positivity) (by positivity)]
      conv => lhs; rhs; rw [e,pow_add]
      ring
    rw [z,← sub_div,abs_div,abs_of_pos (by positivity : 0 < (2:ℝ)^h)]
    exact div_le_div_of_nonneg_right p (by positivity)
  exact (sum_le_sum per).trans_eq (by rw [sum_scale,size,card_range,mul_div_assoc])

lemma lower_box (cy : cycle B T) (ok : good f L) (h r : ℕ) :
    |box h (fun i => f (model B T r (input h i))) - lowerModel B T r f| ≤
      (modulus B:ℝ)/2^h := by
  rw [box,div_sub' (by positivity : (2:ℝ)^h ≠ 0),abs_div,
    abs_of_pos (by positivity : 0 < (2:ℝ)^h)]
  exact div_le_div_of_nonneg_right (lower_cost cy ok h r) (by positivity)

#print axioms upper_box

end
end DyadicEdge
