import OrderLift

/-! For small ordinary orders, group primes by their order and bound their
product by a Mersenne number. For large orders, telescope over odd integers. -/
namespace ShiftGap.Orders
open Finset Real
noncomputable section
open scoped Classical

theorem prod_divides {s : Finset ℕ} {d : ℕ}
    (h : ∀ q ∈ s, Allowed q ∧ ord q = d) :
    (∏ q ∈ s, q) ∣ 2^d-1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s ne ih =>
    have old := fun q (hq : q ∈ s) => h q (mem_insert_of_mem hq)
    obtain ⟨hp,eq⟩ := h p (mem_insert_self ..)
    have cp : p.Coprime (∏ q ∈ s, q) := Nat.Coprime.prod_right
      (fun q hq => (Nat.coprime_primes hp.1 (old q hq).1.1).mpr (by rintro rfl;contradiction))
    have md : 2^d ≡ 1 [MOD p] := ord_iff.mp (dvd_of_eq eq)
    rw [prod_insert ne]
    exact cp.mul_dvd_of_dvd_of_dvd ((Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by decide))).mp
      md.symm) (ih old)

theorem row_size {s : Finset ℕ} {d : ℕ} (hd : 0 < d)
    (h : ∀ q ∈ s, Allowed q ∧ 4096 < q ∧ ord q = d) :
    12*s.card ≤ d := by
  have hp := one_lt_pow₀ (by decide : 1 < (2:ℕ)) hd.ne'
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < (2:ℕ))).mp
  calc
    _ = ∏ _q ∈ s, (2:ℕ)^12 := by rw [prod_const,pow_mul]
    _ ≤ ∏ q ∈ s, q := prod_le_prod₀ (fun _ _ => Nat.zero_le _)
      (fun q hq => (h q hq).2.1.le)
    _ ≤ 2^d-1 := Nat.le_of_dvd (by omega) (prod_divides (fun q hq => ⟨(h q hq).1,(h q hq).2.2⟩))
    _ ≤ _ := Nat.sub_le ..

def cap (d : ℕ) : ℝ := if d ≤ 128 then 1 / (12*4096) else (1/3)*wt d

theorem row {s : Finset ℕ} {d : ℕ} (hd : 0 < d)
    (h : ∀ q ∈ s, Allowed q ∧ 4096 < q ∧ ord q = d ∧ d^2 ≤ 4*q) :
    ∑ q ∈ s, base q ≤ cap d := by
  have card : 12*(s.card:ℝ) ≤ d := by
    exact_mod_cast row_size hd (s:=s) (fun q hq =>
      ⟨(h q hq).1,(h q hq).2.1,(h q hq).2.2.1⟩)
  have dp : 0 < (d:ℝ) := by positivity
  unfold cap
  split
  · calc
      _ ≤ ∑ _q ∈ s, 1/((4096:ℝ)*d) := by
        apply sum_le_sum
        intro q hq
        obtain ⟨_,big,eq,_⟩ := h q hq
        rw [base,eq]
        exact one_div_le_one_div_of_le (by positivity)
          (mul_le_mul_of_nonneg_right (by exact_mod_cast big.le) dp.le)
      _ ≤ _ := by rw [sum_const,nsmul_eq_mul];field_simp;linarith
  calc
    _ ≤ ∑ _q ∈ s, 1/(((d:ℝ)^2/4)*d) := by
      apply sum_le_sum
      intro q hq
      obtain ⟨_,_,eq,sq⟩ := h q hq
      rw [base,eq]
      apply one_div_le_one_div_of_le (by positivity)
      apply mul_le_mul_of_nonneg_right _ dp.le
      rw [div_le_iff₀ (by norm_num),mul_comm _ 4]
      exact_mod_cast sq
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,wt]
      field_simp
      linarith

theorem cap_sum (N : ℕ) : ∑ d ∈ Ioc 0 N, cap d ≤ 1/192 := by
  have sub : Ioc 0 N ⊆ Ioc 0 128 ∪ Ioc 128 N := by
    intro i hi
    simp only [mem_union,mem_Ioc] at *
    omega
  have dis : Disjoint (Ioc 0 128) (Ioc 128 N) := by
    rw [disjoint_left];simp only [mem_Ioc];omega
  have small : ∑ d ∈ Ioc 0 128, cap d = 1/384 := by
    rw [sum_congr rfl (g:=fun _ => 1/((12:ℝ)*4096)) (fun d hd => by
      rw [cap,ite_eq_left (mem_Ioc.mp hd).2])]
    norm_num
  have large : ∑ d ∈ Ioc 128 N, cap d ≤ 1/384 := by
    rw [sum_congr rfl (g:=fun d => (1/3:ℝ)*wt d) (fun d hd => by
      rw [cap,ite_eq_right (not_le.mpr (mem_Ioc.mp hd).1)]),← mul_sum]
    apply (mul_le_mul_of_nonneg_left (tail 128 N (by decide)) (by norm_num : (0:ℝ) ≤ 1/3)).trans
    norm_num
  apply le_trans (sum_le_sum_of_subset_of_nonneg sub (f:=cap) (fun _ _ _ => by
    unfold cap wt;split <;> positivity))
  rw [sum_union dis,small]
  linarith

theorem short_orders {s : Finset ℕ}
    (h : ∀ q ∈ s, Allowed q ∧ 4096 < q ∧ (ord q)^2 ≤ 4*q) :
    ∑ q ∈ s, base q ≤ 1/192 := by
  let N := ∑ q ∈ s, ord q
  have sub : ∀ q ∈ s, ord q ∈ Ioc 0 N := fun q hq => mem_Ioc.mpr
    ⟨ord_pos (h q hq).1,single_le_sum (f:=ord) (fun _ _ => Nat.zero_le _) hq⟩
  rw [← sum_fiberwise_of_maps_to sub]
  apply le_trans _ (cap_sum N)
  apply sum_le_sum
  intro d hd
  apply row (mem_Ioc.mp hd).1
  intro q hq
  obtain ⟨hs,eq⟩ := mem_filter.mp hq
  obtain ⟨pr,big,small⟩ := h q hs
  exact ⟨pr,big,eq,eq ▸ small⟩

end
end ShiftGap.Orders
