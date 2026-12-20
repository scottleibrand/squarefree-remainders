import SpreadBinary

/-! Sum the majorant without any distribution hypothesis on the
Wieferich primes. At most t primes occur at order t. -/
namespace Spread.Binary
open Finset Real Filter ShiftGap ShiftGap.Orders
open scoped Classical Pointwise
noncomputable section
variable {S : Finset ℕ} {B t q m : ℕ} {δ : ℝ}

def bound (q : ℕ) := ceiling (ord q) q
def decay (t : ℕ) := 1 / (t:ℝ)^(3/2:ℝ)

lemma decay_eq (t : ℕ) (hp : 0 < t) : decay t = Real.sqrt t/(t:ℝ)^2 := by
  have pos : (0:ℝ) < t := by positivity
  rw [decay,sqrt_eq_rpow,← Real.rpow_two,← rpow_sub pos,show (1:ℝ)/2-2 = -(3/2) by norm_num,
    Real.rpow_neg pos.le,one_div]

lemma sum_tail (dp : 0 < δ) :
    ∃ B : ℕ, ∀ S : Finset ℕ, (∀ t ∈ S, B < t) → ∑ t ∈ S, decay t ≤ δ := by
  have su : Summable decay := Real.summable_one_div_nat_rpow.mpr (by norm_num)
  obtain ⟨F,hF⟩ := summable_iff_vanishing_norm.mp su _ dp
  refine ⟨F.sup id,fun S hS => ?_⟩
  have dis : Disjoint S F := disjoint_left.mpr fun x hx hf =>
    (hS x hx).not_ge (le_sup (f:=id) hf)
  have le := hF S dis
  rw [norm_of_nonneg (sum_nonneg (fun t _ => by unfold decay;positivity))] at le
  exact le.le

lemma by_order (tp : 0 < t) (h : ∀ q ∈ S, exceptional q ∧ ord q = t) : S.card ≤ t := by
  have pp := one_lt_pow₀ (by decide : 1 < (2:ℕ)) tp.ne'
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < (2:ℕ))).mp
  calc
    _ = ∏ _ ∈ S, (2:ℕ) := (prod_const ..).symm
    _ ≤ ∏ q ∈ S, q := prod_le_prod₀ (fun _ _ => Nat.zero_le _)
      (fun q hq => (h q hq).1.1.1.two_le)
    _ ≤ 2^t-1 := Nat.le_of_dvd (by omega) (prod_divides (fun q hq =>
      ⟨(h q hq).1.1,(h q hq).2⟩))
    _ ≤ _ := Nat.sub_le ..

lemma row (tp : 0 < t) (h : ∀ q ∈ S, exceptional q ∧ ord q = t) :
    ∑ q ∈ S, Real.sqrt (ord q)/(ord q:ℝ)^3 ≤ decay t := by
  rw [sum_congr rfl (g:=fun _ => Real.sqrt (t:ℝ)/(t:ℝ)^3)
    (fun q hq => by rw [(h q hq).2]),sum_scale,decay_eq t tp]
  have le : size S ≤ t := Nat.cast_le.mpr (by_order tp h)
  exact (mul_le_mul_of_nonneg_right le (by positivity : 0 ≤ Real.sqrt (t:ℝ)/(t:ℝ)^3)).trans_eq
    (by field_simp)

lemma order_tail (dp : 0 < δ) :
    ∃ B : ℕ, ∀ S : Finset ℕ, (∀ q ∈ S, exceptional q ∧ B < ord q) →
      ∑ q ∈ S, bound q ≤ δ := by
  obtain ⟨B,bd⟩ := sum_tail (half_pos dp)
  refine ⟨B,fun S h => ?_⟩
  unfold bound ceiling
  rw [sum_add_distrib,← add_halves δ]
  apply add_le_add
  · rw [← sum_fiberwise_of_maps_to (g:=ord) (t:=S.image ord)
      (fun q hq => mem_image_of_mem _ hq)]
    have hi : ∀ t ∈ S.image ord, B < t := by
      intro t ht
      obtain ⟨q,hq,rfl⟩ := mem_image.mp ht
      exact (h q hq).2
    apply le_trans _ (bd _ hi)
    apply sum_le_sum
    intro t ht
    exact row (Nat.zero_le _ |>.trans_lt (hi _ ht)) (fun q hq =>
      ⟨(h q (mem_filter.mp hq).1).1,(mem_filter.mp hq).2⟩)
  have big : ∀ q ∈ S, B < q := fun q hq => (h q hq).2.trans (short (h q hq).1)
  refine le_trans (sum_le_sum ?_) (bd S big)
  intro q hq
  rw [decay_eq _ ((Nat.zero_le _).trans_lt (big _ hq))]

lemma choose_tail (m : ℕ) (T : ℝ) :
    ∃ B : ℕ, T ≤ B ∧ ∀ S : Finset ℕ, (∀ q ∈ S, exceptional q ∧ B < ord q) →
      ∑ q ∈ S, (2:ℝ)^m * bound q ≤ 1/32 := by
  obtain ⟨B,bd⟩ := order_tail (show (0:ℝ) < 1/32/2^m by positivity)
  obtain ⟨A,hA⟩ := exists_nat_gt T
  refine ⟨max A B, hA.le.trans (by exact_mod_cast le_max_left A B), fun S h => ?_⟩
  rw [← mul_sum,mul_comm,← le_div_iff₀ (by positivity)]
  exact bd S (fun q hq => ⟨(h q hq).1,(le_max_right ..).trans_lt (h q hq).2⟩)

end
end Spread.Binary
