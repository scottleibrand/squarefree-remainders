import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Total reciprocal-square weight for adaptive choices without replacement. -/
namespace ShiftGap
open Finset
noncomputable section

def wt (q : ℕ) : ℝ := 1 / (q : ℝ)^2

theorem tail (y M : ℕ) (hy : 0 < y) :
    ∑ q ∈ Ioc y M, wt q ≤ 1 / (y : ℝ) := by
  by_cases le : y ≤ M
  · calc
      _ ≤ ∑ q ∈ Ico y M, (1/(q : ℝ) - 1/((q+1 : ℕ) : ℝ)) := by
        rw [show Ioc y M = Ico (y+1) (M+1) by ext; simp,
          ← sum_Ico_add' wt y M 1]
        apply sum_le_sum
        intro q hq
        have h := (mem_Ico.mp hq).1
        have hp : 0 < (q:ℝ) := by exact_mod_cast (hy.trans_le h)
        unfold wt
        push_cast
        field_simp
        linarith
      _ = 1/(y:ℝ) - 1/(M:ℝ) := by
        have step := sum_Ico_sub (fun i => 1 / (i : ℝ)) le
        simp only [sum_sub_distrib] at step ⊢
        linarith
      _ ≤ _ := sub_le_self _ (by positivity)
  · rw [Ioc_eq_empty (by omega : ¬y < M), sum_empty]
    positivity

def clipped (y q : ℕ) : ℝ := wt (max y q)

theorem clipped_sum (y M : ℕ) (hy : 0 < y) {s : Finset ℕ} (hs : s ⊆ Ioc 0 M) :
    ∑ q ∈ s, clipped y q ≤ 2 / (y : ℝ) := by
  have hsub : s ⊆ Ioc 0 y ∪ Ioc y M := by
    intro q hq
    have h := mem_Ioc.mp (hs hq)
    simp only [mem_union,mem_Ioc]
    omega
  have hd : Disjoint (Ioc 0 y) (Ioc y M) := by
    rw [disjoint_left]
    simp only [mem_Ioc]
    omega
  have h1 : ∑ q ∈ Ioc 0 y, clipped y q = 1 / (y : ℝ) := by
    rw [sum_congr rfl (g:=fun _ => wt y) (fun q hq => by
      unfold clipped; rw [max_eq_left (mem_Ioc.mp hq).2])]
    rw [sum_const, Nat.card_Ioc, Nat.sub_zero, nsmul_eq_mul]
    unfold wt
    have : 0 < (y:ℝ) := by exact_mod_cast hy
    field_simp
  have h2 : ∑ q ∈ Ioc y M, clipped y q ≤ 1 / (y:ℝ) := by
    rw [sum_congr rfl (g:=wt) (fun q hq => by
      unfold clipped; rw [max_eq_right (mem_Ioc.mp hq).1.le])]
    exact tail y M hy
  calc
    _ ≤ ∑ q ∈ Ioc 0 y ∪ Ioc y M, clipped y q :=
      sum_le_sum_of_subset_of_nonneg hsub (by intros; unfold clipped wt; positivity)
    _ ≤ _ := by rw [sum_union hd,h1]; exact (add_le_add_right h2 _).trans_eq (by ring)

def cost (y q : ℕ) : ℝ := ((y:ℝ) / q)^2
def budget (y : ℕ) (s : Finset ℕ) : ℝ := ∏ q ∈ Ioc 0 y \ s, cost y q

theorem budget_one (y : ℕ) (s : Finset ℕ) : 1 ≤ budget y s := by
  apply one_le_prod₀
  intro q hq
  have h := mem_Ioc.mp (mem_sdiff.mp hq).1
  apply one_le_pow₀
  exact (one_le_div (by exact_mod_cast h.1 : 0 < (q : ℝ))).mpr (by exact_mod_cast h.2)

theorem spend {q y : ℕ} (hq : 0 < q) {s : Finset ℕ} (hs : q ∉ s) :
    wt q * budget y (insert q s) = clipped y q * budget y s := by
  unfold budget clipped
  rw [sdiff_insert]
  by_cases le : q ≤ y
  · have h := mem_sdiff.mpr ⟨mem_Ioc.mpr ⟨hq,le⟩,hs⟩
    rw [max_eq_left le, ← prod_erase_mul _ (cost y) h]
    have hy := hq.trans_le le
    unfold cost wt
    have : 0 < (y:ℝ) := by exact_mod_cast hy
    have : 0 < (q:ℝ) := by exact_mod_cast hq
    field_simp
  · rw [max_eq_right (by omega : y ≤ q), erase_eq_of_notMem (by simp [le])]

theorem initial_budget (y : ℕ) : budget y ∅ ≤ Real.exp y ^ 2 := by
  have p : ∏ q ∈ Ioc 0 y, q = y.factorial := by
    rw [show Ioc 0 y = Ico (0+1) (y+1) by ext; simp; omega,
      ← prod_Ico_add' (fun q => q) 0 y 1, Nat.Ico_zero_eq_range]
    exact prod_range_add_one_eq_factorial _
  have prod : ∏ q ∈ Ioc 0 y, (q:ℝ) = (y.factorial:ℝ) := by rw [← Nat.cast_prod, p]
  unfold budget cost
  rw [sdiff_empty, prod_pow,prod_div_distrib,prod_const,Nat.card_Ioc,
    Nat.sub_zero,prod]
  exact pow_le_pow_left₀ (by positivity)
    (Real.pow_div_factorial_le_exp _ (by positivity) _) 2

end
end ShiftGap
