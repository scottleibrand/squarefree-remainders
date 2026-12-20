import OrderTail

/-! A numerical reduction to a sum over Wieferich primes.
All bounds on the ordinary part are unconditional. -/
namespace ShiftGap.Orders
open Finset Real Rankin Branch Filter
noncomputable section
open scoped Classical

lemma telescope (N : ℕ) :
    ∑ i ∈ range N, Branch.w (oddTail (2046+i)) ≤ 1/64 := by
  calc
    _ ≤ ∑ i ∈ range N, (tel (2046+i) - tel (2046+(i+1))) :=
      sum_le_sum (fun i _ => middle_odd _)
    _ = tel (2046+0) - tel (2046+N) := sum_range_sub' (fun i => tel (2046+i)) N
    _ ≤ tel (2046+0) := sub_le_self _ (by unfold tel;positivity)
    _ = _ := by
      have eq : √(4096:ℝ) = 64 := by
        rw [show (4096:ℝ) = 64^2 by norm_num,sqrt_sq (by norm_num)]
      norm_num [tel,eq,one_div]

theorem odd_tail {s : Finset ℕ} (h : ∀ q ∈ s, Allowed q ∧ 4096 < q) :
    ∑ q ∈ s, Branch.w q ≤ 1/64 := by
  let N := (∑ q ∈ s, q)+1
  let f := fun i => oddTail (2046+i)
  have sub : s ⊆ (range N).image f := by
    intro q hq
    obtain ⟨pr,big⟩ := h q hq
    obtain ⟨i,eq⟩ := pr.1.odd_of_ne_two pr.2.ne'
    have l : q ≤ ∑ q ∈ s, q := single_le_sum (f:=id) (by intros;exact Nat.zero_le _) hq
    exact mem_image.mpr ⟨i-2048,mem_range.mpr (by unfold N;omega),by unfold f oddTail;omega⟩
  exact (sum_le_sum_of_subset_of_nonneg sub (fun q _ _ => w_nn q)).trans
    ((sum_image_le_of_nonneg (fun q _ => w_nn q)).trans (telescope N))

theorem long_orders {s : Finset ℕ}
    (h : ∀ q ∈ s, Allowed q ∧ 4096 < q ∧ 4*q ≤ (ord q)^2) :
    ∑ q ∈ s, base q ≤ 1/128 := by
  calc
    _ ≤ ∑ q ∈ s, (1/2)*Branch.w q := by
      apply sum_le_sum
      intro q hq
      obtain ⟨pr,_,le⟩ := h q hq
      have pos := pr.1.pos
      have lo : 2*√(q:ℝ) ≤ ord q := by
        apply le_of_sq_le_sq _ (by positivity)
        rw [mul_pow,sq_sqrt (by positivity),show (2:ℝ)^2 = 4 by norm_num]
        exact_mod_cast le
      rw [base,Branch.w,one_div,one_div,one_div,← mul_inv,← mul_assoc,mul_comm 2,mul_assoc]
      have op := ord_pos pr
      rw [inv_le_inv₀ (by positivity) (by positivity)]
      exact mul_le_mul_of_nonneg_left lo (by positivity)
    _ ≤ _ := by
      rw [← mul_sum]
      apply (mul_le_mul_of_nonneg_left (odd_tail (s:=s) (fun q hq =>
        ⟨(h q hq).1,(h q hq).2.1⟩)) (by norm_num : (0:ℝ) ≤ 1/2)).trans
      norm_num

theorem tail_bound {s : Finset ℕ} (h : ∀ q ∈ s, Allowed q ∧ 4096 < q) :
    ∑ q ∈ s, base q ≤ 1/192 + 1/128 := by
  rw [← sum_filter_add_sum_filter_not s (fun q => (ord q)^2 ≤ 4*q)]
  apply add_le_add
  · apply short_orders
    intro q hq
    obtain ⟨mem,sq⟩ := mem_filter.mp hq
    exact ⟨(h q mem).1,(h q mem).2,sq⟩
  apply long_orders
  intro q hq
  obtain ⟨mem,sq⟩ := mem_filter.mp hq
  exact ⟨(h q mem).1,(h q mem).2,(lt_of_not_ge sq).le⟩

theorem base_bound {s : Finset ℕ} (h : ∀ q ∈ s, Allowed q) :
    ∑ q ∈ s, base q ≤ 8/25 + (1/192 + 1/128) := by
  rw [← sum_filter_add_sum_filter_not s (fun q => q ≤ 4096)]
  exact add_le_add
    (small_sum (fun q hq => ⟨h q (mem_filter.mp hq).1,(mem_filter.mp hq).2⟩))
    (tail_bound (fun q hq => ⟨h q (mem_filter.mp hq).1,lt_of_not_ge (mem_filter.mp hq).2⟩))

/-- The only global hypothesis. W means 2^(q−1) = 1 mod q². -/
def WieferichBound : Prop :=
  ∀ s : Finset ℕ, (∀ q ∈ s, Allowed q ∧ W q) → ∑ q ∈ s, 1/(ord q:ℝ) ≤ 2/3

theorem sufficient (hyp : WieferichBound) : reserve := by
  refine ⟨8/25 + (1/192 + 1/128) + 2/3,by norm_num,?_⟩
  intro s hs
  apply (sum_le_sum (fun q hq => majorant (hs q hq))).trans
  rw [sum_add_distrib]
  apply add_le_add (base_bound hs)
  have sm := hyp (s.filter W) (fun q hq => ⟨hs q (mem_filter.mp hq).1,(mem_filter.mp hq).2⟩)
  rw [sum_filter] at sm
  exact sm

theorem power_saving (hyp : WieferichBound) {ε : ℝ} (he : 0 < ε) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ X : ℕ in atTop,
      ∀ A : Finset ℕ, (∀ n ∈ A, n ≤ X) → (∀ n ∈ A, Odd n) →
      (∀ n ∈ A, Fails n) → (A.card:ℝ) ≤ D*(X:ℝ)^(2/3+ε) :=
  conditional (sufficient hyp) he

end
end ShiftGap.Orders
