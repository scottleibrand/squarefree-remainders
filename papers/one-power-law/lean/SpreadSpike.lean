import SpreadActive

/-! A fixed positive proportion of all preliminary tuples avoids
the active Wieferich obstruction. Long orders use only the product budget. -/
namespace Spread.Binary
open Finset Real ShiftGap ShiftGap.Orders ShiftGap.Rankin
open ShiftGap.Branch (P)
open scoped Classical
noncomputable section

variable {q L r m B n C : ℕ} {S : Finset ℕ}

def mass (L n : ℕ) := ∑ q ∈ shortSet L, debit q n

lemma mass_nn (L n : ℕ) : 0 ≤ mass L n := sum_nonneg (fun _ _ => debit_nn ..)

theorem average (p : Plan r m B) (len : 2*m*B ≤ L)
    (legal : ∀ w ∈ box L m, value w ≤ n) :
    ∑ w ∈ box L m, mass L (n-value w) ≤ (L:ℝ)^m * (17/32) := by
  unfold mass
  rw [sum_comm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (p.total (shortSet L)
    (fun _ h => (shortMem.mp h).1)) (by positivity : 0 ≤ (L:ℝ)^m))
  rw [mul_sum]
  exact sum_le_sum fun _ h =>
    active_cost p len (shortMem.mp h).1 (shortMem.mp h).2 legal

lemma few_long (cp : 0 < C) (big : 2^(32*C) ≤ L) (cheap : P S ≤ 2^(C*L))
    (h : ∀ q ∈ S, exceptional q ∧ L < ord q) :
    ∑ q ∈ S, 1/(ord q:ℝ) ≤ 1/32 := by
  have count : 32*S.card ≤ L := by
    apply le_of_mul_le_mul_left _ cp
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < (2:ℕ))).mp
    calc
      _ = ∏ _ ∈ S, (2:ℕ)^(32*C) := by rw [prod_const,← pow_mul];ring
      _ ≤ P S := prod_le_prod₀ (fun _ _ => Nat.zero_le _)
        (fun q hq => big.trans (le_of_lt ((h q hq).2.trans (short (h q hq).1))))
      _ ≤ _ := cheap
  have lp : (0:ℝ)<L := by exact_mod_cast (lt_of_lt_of_le (by positivity) big)
  calc
    _ ≤ ∑ _ ∈ S, 1/(L:ℝ) := sum_le_sum fun q hq =>
      one_div_le_one_div_of_le lp (by exact_mod_cast (h q hq).2.le)
    _ = size S * (1/L) := sum_scale ..
    _ ≤ _ := by
      have bd : 32*size S ≤ (L:ℝ) := by unfold size;exact_mod_cast count
      field_simp
      linarith

theorem detects (cp : 0 < C) (big : 2^(32*C) ≤ L) (le : n ≤ 2^(C*L))
    (sp : spike n) : 5/8 ≤ mass L n := by
  obtain ⟨S,good,cheap,total⟩ := sp
  have pr (q : ℕ) (hq : q ∈ S) : exceptional q :=
    ⟨(good q hq).1,(good q hq).2.1⟩
  let T := S.filter fun q => ¬ord q ≤ L
  have sub : T ⊆ S := filter_subset ..
  have pay : P T ≤ P S :=
    prod_le_prod_of_subset_of_one_le sub (fun q hq _ => (pr q hq).1.1.pos)
  have out := few_long cp big (pay.trans (cheap.le.trans le))
    (fun q hq => ⟨pr _ (sub hq),lt_of_not_ge (mem_filter.mp hq).2⟩)
  let U := S.filter fun q => ord q ≤ L
  have within : U ⊆ shortSet L := fun q hq => shortMem.mpr
    ⟨pr _ (mem_filter.mp hq).1,(mem_filter.mp hq).2⟩
  have inside : ∑ q ∈ U, 1/(ord q:ℝ) ≤ mass L n := by
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg (f:=fun q => debit q n) within
      (fun _ _ _ => debit_nn ..))
    apply sum_le_sum
    intro q hq
    have mem := (mem_filter.mp hq).1
    rw [debit,yes (live_of (pr q mem) (good q mem).2.2)]
  rw [← sum_filter_add_sum_filter_not S (fun q => ord q ≤ L)] at total
  change 2/3 < (∑ q ∈ U, 1/(ord q:ℝ)) + ∑ q ∈ T, 1/(ord q:ℝ) at total
  linarith

def clear (L m n : ℕ) := (box L m).filter (fun w => ¬spike (n-value w))

theorem plenty (p : Plan r m B) (len : 2*m*B ≤ L)
    (cp : 0 < C) (big : 2^(32*C) ≤ L) (le : n ≤ 2^(C*L))
    (legal : ∀ w ∈ box L m, value w ≤ n) :
    (L:ℝ)^m / 8 ≤ size (clear L m n) := by
  let U := (box L m).filter fun w => spike (n-value w)
  have left : size U * (5/8) ≤ (L:ℝ)^m * (17/32) := by
    rw [← sum_scale]
    refine le_trans ?_ (average p len legal)
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg (s:=U) (filter_subset ..)
      (fun _ _ _ => mass_nn ..))
    exact sum_le_sum fun w hw => detects cp big ((Nat.sub_le ..).trans le) (mem_filter.mp hw).2
  have eq : size U + size (clear L m n) = (L:ℝ)^m := by
    unfold U
    rw [← box_size,clear,size,size,size,← Nat.cast_add,card_filter_add_card_filter_not]
  linarith [show (0:ℝ) ≤ (L:ℝ)^m by positivity]

end
end Spread.Binary
