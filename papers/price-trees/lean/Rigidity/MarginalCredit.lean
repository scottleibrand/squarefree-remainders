import Rigidity.MarginalExact

namespace Rigidity
open Real Finset
open scoped Classical
noncomputable section
variable {rs : BlockRows} {w : ℕ} {ps : List ℕ}

private theorem balanced_vacancy (hc : cleanRows rs) (hm : meansMatch rs) (w : ℕ) :
    2 * capacities rs w ≤ capacities rs (2*w) + capacities rs (2*w+1) := by
  suffices h : (2:ℝ) * capacities rs w ≤ (capacities rs (2*w):ℝ) + capacities rs (2*w+1) by
    exact_mod_cast h
  rw [hm,hm,hm,← mul_add,mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  unfold trieMean
  rw [mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro x _
  rw [← mul_add,mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ ((trieRun rs).nonneg x)
  rw [two_mul]
  have h₁ := trieVacancy_mono hc x (2*w)
  have h₂ := trieVacancy_mono hc x (2*w+1)
  rw [show 2*w/2 = w by omega] at h₁
  rw [show (2*w+1)/2 = w by omega] at h₂
  exact add_le_add (Nat.cast_le.mpr h₁) (Nat.cast_le.mpr h₂)

theorem rowCredit_mean (hc : cleanRows rs) (hl : rs.length ≤ 31) (w : ℕ) (ps : List ℕ) :
    (rowCredit (capacities rs) w ps:ℝ) = massDen *
      trieMean (trieRun rs) (fun s => (rowCredit (vacancy s) w ps : ℝ)) := by
  have hm := trie_capacities hc hl
  rw [rowCredit,Nat.cast_add,Nat.cast_mul,Nat.cast_sub (balanced_vacancy hc hm w),
    Nat.cast_add,Nat.cast_mul,hm,hm,hm,merge_mean hc hm]
  unfold trieMean
  simp only [mul_sum,← sum_add_distrib,← sum_sub_distrib,sum_mul]
  apply sum_congr rfl
  intro x _
  have h₁ := trieVacancy_mono hc x (2*w)
  have h₂ := trieVacancy_mono hc x (2*w+1)
  rw [show 2*w/2 = w by omega] at h₁
  rw [show (2*w+1)/2 = w by omega] at h₂
  have ht := add_le_add h₁ h₂
  rw [← two_mul] at ht
  rw [rowCredit,Nat.cast_add,Nat.cast_mul,Nat.cast_sub ht]
  push_cast
  ring

theorem rowCredit_sound (hc : cleanRows ((w,ps)::rs)) (hl : rs.length ≤ 31) :
    reward (rowCredit (capacities rs) w ps) ≤ (trieRun ((w,ps)::rs)).credit 0 := by
  have hs := cleanRows_tail hc
  have h0 := hc.2 (w,ps) List.mem_cons_self
  rw [reward,rowCredit_mean hs hl,creditDen,Nat.cast_mul,
    mul_div_mul_left _ _ (by norm_num [massDen,treeDen])]
  unfold trieMean
  rw [div_eq_mul_inv,sum_mul]
  change _ ≤ ∑ x, (trieRun rs).p x *
      stepCredit (childStep (trieChoice ((trieRun rs).state x) w ps))
  refine sum_le_sum fun x _ => ?_
  rw [mul_assoc,← div_eq_mul_inv]
  apply mul_le_mul_of_nonneg_left _ ((trieRun rs).nonneg x)
  exact trie_credit (trieVacancy_mono hs x) h0.1
    (trie_unseen hs x w h0.1 (List.nodup_cons.mp hc.1).1) h0.2.2


theorem blockCredit_sound (hc : cleanRows rs) (hl : rs.length ≤ 31) {i : ℕ} (hi : i < rs.length) :
    reward (blockCredit (rs.getD i (0,[])).1 rs) ≤ (trieRun rs).credit i := by
  induction rs generalizing i with
  | nil => simp at hi
  | cons e rs ih =>
    obtain ⟨w,ps⟩ := e
    rw [List.length_cons] at hl hi
    cases i with
    | zero => simpa [blockCredit] using rowCredit_sound hc (by omega)
    | succ i =>
      have hw := (List.nodup_cons.mp hc.1).1
      have hn : (rs.getD i (0,[])).1 ≠ w := by
        intro he
        have hm : rs.getD i (0,[]) ∈ rs := by
          simp [List.getD,List.getElem?_eq_getElem (show i < rs.length by omega)]
        apply hw
        change w ∈ rs.map Prod.fst
        rw [← he]
        exact List.mem_map_of_mem hm
      rw [List.getD_cons_succ,blockCredit,ite_eq_right (by simpa using hn)]
      exact ih (cleanRows_tail hc) (by omega) (by omega)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2600000 in
theorem treeRows_clean {a : BlockRows} (ha : a ∈ treeLaw) :
    cleanRows a ∧ a.length = 31 := by
  have ht : (treeLaw.all fun rows =>
      decide (rows.map Prod.fst).Nodup && decide (rows.length = 31) &&
        rows.all fun e => decide (0 < e.1 ∧ e.1 < 32) && e.2.all fun p => decide (p < treeDen)) =
      true := by decide +kernel
  have hh := List.all_eq_true.mp ht _ ha
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hh
  exact ⟨⟨hh.1.1, fun e he => ⟨(hh.2 e he).1.1,(hh.2 e he).1.2,(hh.2 e he).2⟩⟩,hh.1.2⟩

theorem cleanRows_prefix {a : BlockRows} (ha : a ∈ treeLaw) (n : ℕ) :
    cleanRows (a.take n) ∧ (a.take n).length ≤ 31 := by
  obtain ⟨⟨hd,hp⟩,hl⟩ := treeRows_clean ha
  refine ⟨⟨hd.sublist ((List.take_sublist n a).map _),
    fun _ he => hp _ (List.mem_of_mem_take he)⟩,?_⟩
  simp [hl]

end
end Rigidity
