import SurviveProduct
import OrderMass

/-! A shrinking tail bound for all ordinary primes, independent of n. -/
namespace ShiftGap.Orders
open Finset Real Rankin Branch
open scoped Classical
noncomputable section
variable {s : Finset ℕ} {y d : ℕ}

lemma row_clipped (large : 64 ≤ y) (hd : 0 < d)
    (h : ∀ q ∈ s, Allowed q ∧ 4*y^2 < q ∧ ord q = d ∧ d^2 ≤ q) :
    ∑ q ∈ s, base q ≤ clipped y d := by
  have dp : 0 < (d:ℝ) := by positivity
  have mp : 0 < ((max y d:ℕ):ℝ) := by positivity
  have c : 12*s.card ≤ d := row_size hd (by
    intro q hq
    obtain ⟨pr,big,e,_⟩ := h q hq
    have yl : 64^2 ≤ y^2 := Nat.pow_le_pow_left large 2
    exact ⟨pr,by omega,e⟩)
  have size : (s.card:ℝ) ≤ d := by exact_mod_cast (show s.card ≤ d by omega)
  calc
    _ ≤ ∑ _q ∈ s, 1/((((max y d:ℕ):ℝ)^2)*d) := by
      apply sum_le_sum
      intro q hq
      obtain ⟨_,big,e,sq⟩ := h q hq
      rw [base,e]
      apply one_div_le_one_div_of_le (by positivity)
      apply mul_le_mul_of_nonneg_right _ dp.le
      exact_mod_cast (show (max y d)^2 ≤ q by
        rcases le_total y d with le | le
        · rw [max_eq_right le];exact sq
        rw [max_eq_left le];omega)
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,clipped,wt]
      field_simp
      linarith

lemma rows_clipped (large : 64 ≤ y)
    (h : ∀ q ∈ s, Allowed q ∧ 4*y^2 < q ∧ (ord q)^2 ≤ q) :
    ∑ q ∈ s, base q ≤ 2/(y:ℝ) := by
  let N := ∑ q ∈ s, ord q
  have sub : ∀ q ∈ s, ord q ∈ Ioc 0 N := fun q hq => mem_Ioc.mpr
    ⟨ord_pos (h q hq).1,single_le_sum (f:=ord) (fun _ _ => Nat.zero_le _) hq⟩
  rw [← sum_fiberwise_of_maps_to sub]
  apply le_trans _ (clipped_sum y N (by omega) (s:=Ioc 0 N) Subset.rfl)
  apply sum_le_sum
  intro d hd
  apply row_clipped large (mem_Ioc.mp hd).1
  intro q hq
  obtain ⟨hs,eq⟩ := mem_filter.mp hq
  obtain ⟨pr,big,small⟩ := h q hs
  exact ⟨pr,big,eq,eq ▸ small⟩

lemma shifted_tail (a N : ℕ) :
    ∑ i ∈ range N, Branch.w (oddTail (a+i)) ≤ tel a := by
  calc
    _ ≤ ∑ i ∈ range N, (tel (a+i) - tel (a+(i+1))) := by
      apply sum_le_sum
      intro i _
      rw [← Nat.add_assoc a i 1]
      exact middle_odd (a+i)
    _ = tel (a+0) - tel (a+N) := sum_range_sub' (fun i => tel (a+i)) N
    _ ≤ tel a := by rw [Nat.add_zero];exact sub_le_self _ (by unfold tel;positivity)

lemma odd_clipped (large : 64 ≤ y)
    (h : ∀ q ∈ s, Allowed q ∧ 4*y^2 < q) :
    ∑ q ∈ s, Branch.w q ≤ 1/(y:ℝ) := by
  let N := (∑ q ∈ s, q)+1
  let f := fun i => oddTail (y^2+i)
  have sub : s ⊆ (range N).image f := by
    intro q hq
    obtain ⟨pr,big⟩ := h q hq
    have yl : 64^2 ≤ y^2 := Nat.pow_le_pow_left large 2
    obtain ⟨i,eq⟩ := pr.1.odd_of_ne_two pr.2.ne'
    have l : q ≤ ∑ q ∈ s, q := single_le_sum (f:=id) (by intros;exact Nat.zero_le _) hq
    exact mem_image.mpr ⟨i-y^2-2,mem_range.mpr (by unfold N;omega),by unfold f oddTail;omega⟩
  calc
    _ ≤ ∑ i ∈ range N, Branch.w (f i) :=
      (sum_le_sum_of_subset_of_nonneg sub (fun q _ _ => w_nn q)).trans
        (sum_image_le_of_nonneg (fun q _ => w_nn q))
    _ ≤ tel (y^2) := shifted_tail (y^2) N
    _ ≤ _ := by
      have yp : 0 < y := by omega
      rw [tel,Nat.cast_pow]
      apply one_div_le_one_div_of_le (by positivity)
      exact Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg (y:ℝ)])

lemma long_clipped (large : 64 ≤ y)
    (h : ∀ q ∈ s, Allowed q ∧ 4*y^2 < q ∧ q ≤ (ord q)^2) :
    ∑ q ∈ s, base q ≤ 1/(y:ℝ) := by
  apply le_trans _ (odd_clipped large (s:=s) (fun q hq => ⟨(h q hq).1,(h q hq).2.1⟩))
  apply sum_le_sum
  intro q hq
  obtain ⟨pr,_,le⟩ := h q hq
  have qp := pr.1.pos
  have lo : √(q:ℝ) ≤ ord q := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_sqrt (by positivity)]
    exact_mod_cast le
  rw [base,Branch.w]
  apply one_div_le_one_div_of_le (by positivity)
  exact mul_le_mul_of_nonneg_left lo (by positivity)

theorem ordinary_tail (large : 64 ≤ y)
    (h : ∀ q ∈ s, Allowed q ∧ 4*y^2 < q ∧ ¬ W q) :
    ∑ q ∈ s, density q ≤ 3/(y:ℝ) := by
  apply le_trans (b:=∑ q ∈ s, base q)
  · apply sum_le_sum
    intro q hq
    obtain ⟨pr,_,no⟩ := h q hq
    simpa [extra,no] using majorant pr
  rw [← sum_filter_add_sum_filter_not s (fun q => (ord q)^2 ≤ q),
    show (3:ℝ)=2+1 by norm_num,add_div]
  apply add_le_add
  · apply rows_clipped large
    intro q hq
    obtain ⟨mem,sq⟩ := mem_filter.mp hq
    exact ⟨(h q mem).1,(h q mem).2.1,sq⟩
  apply long_clipped large
  intro q hq
  obtain ⟨mem,sq⟩ := mem_filter.mp hq
  exact ⟨(h q mem).1,(h q mem).2.1,le_of_not_ge sq⟩

end
end ShiftGap.Orders
