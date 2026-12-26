import DyadicBlocks

/-! Transfer an average approximation through a statistic with a specified Lipschitz constant. -/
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

variable {P E : ℕ → ℝ}

lemma const_box (h : ℕ) (c : ℝ) : box h (fun _ => c) = c := by
  rw [box,sum_scale,size,card_range,Nat.cast_pow,Nat.cast_ofNat,
    mul_div_cancel_left₀ _ (by positivity)]

lemma box_add (h : ℕ) (p q : ℕ → ℝ) :
    box h (fun i => p i + q i) = box h p + box h q := by
  rw [box,box,box,sum_add_distrib,add_div]

lemma transfer (ok : good f L) (bp : 0 < B) (le : k ≤ h)
    (unit : ∀ i < 2^h, 0 ≤ P i ∧ P i ≤ 1)
    (dist : ∀ i < 2^h, |truncated B k (input h i)-P i| ≤ δ + E i) :
    |block h (fun n => f (fraction k n))-box h (fun i => f (P i))| ≤
      L * (5/(B:ℝ) + δ + box h E) := by
  let g i := |fraction k (input h i)-truncated B k (input h i)|
  have s : box h g ≤ 5/(B:ℝ) := (tail h k B le bp).2
  refine le_trans (b:=L * box h (fun i => g i + δ + E i)) ?_ ?_
  · rw [block,box,box,← sub_div,abs_div,abs_of_pos (by positivity : 0 < (2:ℝ)^h),
      ← mul_div_assoc,← sum_sub_distrib,Finset.mul_sum]
    apply div_le_div_of_nonneg_right _ (by positivity)
    refine (abs_sum_le_sum_abs ..).trans (sum_le_sum ?_)
    intro i hi
    have l := mem_range.mp hi
    have o := (bounds l).2.2
    have d := (Nat.cast_pos (α:=ℝ)).mpr (Screen.positive o (by rw [ht l];omega : k < H (input h i)))
    have a : 0 ≤ fraction k (input h i) := by unfold fraction; positivity
    have b : fraction k (input h i) ≤ 1 :=
      (div_le_one d).mpr (Nat.cast_le.mpr (Buffer.smaller o k))
    refine (ok.2.2 _ _ a b (unit i l).1 (unit i l).2).trans ?_
    apply mul_le_mul_of_nonneg_left _ ok.1.le
    exact (abs_sub_le _ (truncated B k (input h i)) _).trans
      ((add_le_add le_rfl (dist i l)).trans_eq (add_assoc ..).symm)
  rw [box_add,box_add,const_box]
  exact mul_le_mul_of_nonneg_left (add_le_add (add_le_add s le_rfl) le_rfl) ok.1.le

#print axioms transfer

end
end DyadicEdge
