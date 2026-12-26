import PlusTranslate

/-! One small exceptional set, uniform over the height and the number
of subtractions. A factor H pays for conditioning on a positive result. -/
namespace PlusRow
open Finset Representation Spread BinaryLayer Real
open PowerCounts (domain)
open scoped Classical
noncomputable section
variable {B m H r X : ℕ} {δ η : ℝ}

lemma heavy_count (ep : 0 < η) (X B : ℕ) (δ : ℝ) (H m r : ℕ) :
    size (domain X (heavy B δ η H m r)) ≤ (H:ℝ)^(m+1)*(rowCost B δ m X/η) := by
  let A := domain X (heavy B δ η H m r)
  have lp : 0 ≤ rowCost B δ m X := size_nonneg _
  by_cases ok : A.Nonempty
  · obtain ⟨u,hu⟩ := ok
    have lt := (mem_filter.mp hu).2.2.1
    have cp : 0 < (H.choose r:ℝ) := Nat.cast_pos.mpr (Nat.choose_pos lt.le)
    have level : ∀ n ∈ A, Nat.log 2 n = H := fun n hn => (mem_filter.mp hn).2.1
    have sub : A ⊆ Ioc 0 X := filter_subset ..
    have le (n) (hn : n ∈ A) : η*(H.choose r:ℝ) ≤ bill B δ H m n r * H := by
      have np := (mem_Ioc.mp (sub hn)).1
      have low := Nat.pow_log_le_self 2 np.ne'
      rw [level n hn] at low
      have t : (H.choose r:ℝ) ≤ size (viable H r n) * H := by
        unfold size
        exact_mod_cast (Nat.le_mul_of_pos_right (H.choose r)
          (by omega : 0 < H-r)).trans (floor_count (by omega) low)
      have b : η*size (viable H r n) < bill B δ H m n r := (mem_filter.mp hn).2.2.2
      refine (mul_le_mul_of_nonneg_left t ep.le).trans ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right b.le (by positivity)
    have c := sum_le_sum le
    rw [sum_scale,← sum_mul] at c
    have p := c.trans (mul_le_mul_of_nonneg_right (all_sets sub level B δ m r) (Nat.cast_nonneg _))
    rw [← mul_div_assoc,le_div_iff₀ ep]
    apply le_of_mul_le_mul_right _ cp
    rw [mul_assoc (size A)]
    exact p.trans_eq (by rw [pow_succ];ring)
  change size A ≤ _
  rw [not_nonempty_iff_eq_empty.mp ok,size,card_empty,Nat.cast_zero]
  positivity

theorem uniform (ep : 0 < η) (X B : ℕ) (δ : ℝ) (m : ℕ) :
    size (domain X (rare B δ η m)) ≤ ((Nat.log 2 X:ℝ)+1)^(m+3)*(rowCost B δ m X/η) := by
  let L := range (Nat.log 2 X+1)
  let U := fun p : ℕ × ℕ => domain X (heavy B δ η p.1 m p.2)
  have sub : domain X (rare B δ η m) ⊆ (L ×ˢ L).biUnion U := by
    intro n hn
    obtain ⟨a,r,h⟩ := mem_filter.mp hn
    have le := Nat.log_mono_right (b:=2) (mem_Ioc.mp a).2
    have lt := h.2.1
    exact mem_biUnion.mpr ⟨(Nat.log 2 n,r),mem_product.mpr
      ⟨mem_range.mpr (by omega),mem_range.mpr (by omega)⟩,mem_filter.mpr ⟨a,h⟩⟩
  have union : size ((L ×ˢ L).biUnion U) ≤ ∑ p ∈ L ×ˢ L, size (U p) := by
    unfold size
    rw [← Nat.cast_sum]
    exact Nat.cast_le.mpr card_biUnion_le
  have bound (p : ℕ × ℕ) (hp : p ∈ L ×ˢ L) :
      size (U p) ≤ ((Nat.log 2 X:ℝ)+1)^(m+1)*(rowCost B δ m X/η) := by
    have le := mem_range.mp (mem_product.mp hp).1
    refine (heavy_count ep X B δ p.1 m p.2).trans ?_
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
      (by exact_mod_cast le.le) _) (div_nonneg (size_nonneg _) ep.le)
  refine ((size_mono sub).trans union).trans ((sum_le_sum bound).trans_eq ?_)
  rw [sum_scale,size,card_product]
  simp only [L,card_range,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  rw [show m+3=m+1+2 by omega,pow_add _ (m+1) 2]
  ring

#print axioms uniform
end
end PlusRow
