import Rigidity.Models
import Rigidity.Windows
import Mathlib.Tactic.Linarith

/-! Semantic checks on definitions that are otherwise easy to misread. -/
namespace Rigidity
open Finset Filter Real
open scoped Classical

theorem polyUpper_fixed {z : ℝ} (h : polyUpper z) : polyUpperFixed z :=
  fun F _ _ ε hε => (h ε hε).mono fun _ hn => hn F

theorem delta_bound (n : ℕ) : delta n ≤ n.divisors.card :=
  ciSup_le fun _ => card_le_card (filter_subset _ _)

theorem delta_attained (n : ℕ) : ∃ t, (logWindow n t).card = delta n := by
  exact Nat.sSup_mem (Set.range_nonempty fun t => (logWindow n t).card)
    ⟨n.divisors.card,by
      rintro _ ⟨t,rfl⟩
      exact card_le_card (filter_subset _ _)⟩

/-- The continuous window can be anchored at a divisor. -/
theorem delta_discrete (n : ℕ) :
    delta n = n.divisors.sup (fun d => (logWindow n (log d)).card) := by
  apply le_antisymm
  · obtain ⟨t,ht⟩ := delta_attained n
    rw [← ht]
    by_cases hn : (logWindow n t).Nonempty
    · let d := (logWindow n t).min' hn
      have hd : d ∈ logWindow n t := min'_mem _ _
      obtain ⟨hdn,hlo,_⟩ := mem_filter.mp hd
      refine le_trans ?_ (le_sup (f := fun d : ℕ => (logWindow n (log d)).card) hdn)
      apply card_le_card
      intro x hx
      have hh : d ≤ x := min'_le _ _ hx
      obtain ⟨hxn,_,hhi⟩ := mem_filter.mp hx
      have dp : (0:ℝ) < d := by exact_mod_cast Nat.pos_of_mem_divisors hdn
      exact mem_filter.mpr ⟨hxn,log_le_log dp (by exact_mod_cast hh), by linarith⟩
    · simp [not_nonempty_iff_eq_empty.mp hn]
  · apply Finset.sup_le
    intro d _
    apply le_ciSup (f := fun t => (logWindow n t).card) _ (log d)
    refine ⟨n.divisors.card,?_⟩
    rintro _ ⟨t,rfl⟩
    exact card_le_card (filter_subset _ _)

theorem delta_closed_multiplicative (n : ℕ) :
    delta n = n.divisors.sup (fun d =>
      (n.divisors.filter fun i => d ≤ i ∧ (i:ℝ) ≤ exp 1 * d).card) := by
  rw [delta_discrete]
  refine Finset.sup_congr rfl fun d hd => congrArg Finset.card ?_
  unfold logWindow
  apply filter_congr
  intro i hi
  have dp : (0:ℝ) < d := by exact_mod_cast Nat.pos_of_mem_divisors hd
  have ip : (0:ℝ) < i := by exact_mod_cast Nat.pos_of_mem_divisors hi
  rw [log_le_log_iff dp ip,log_le_iff_le_exp ip, exp_add,exp_log dp,mul_comm]
  norm_cast

/-- Inclusion cylinder probabilities characterize the independent law
on a finite ambient set, including the deterministic coordinate 1. -/
theorem logProb_contains {D : ℝ} {R : Finset ℕ} (hr : R ⊆ ambient D) :
    logProb D (fun A => R ⊆ A) = ∏ i ∈ R, (1:ℝ) / i := by
  let f := fun i : ℕ => (1:ℝ)/i
  let g := fun i : ℕ => if i ∈ R then (0:ℝ) else 1 - f i
  calc
    _ = ∑ A ∈ (ambient D).powerset, (∏ i ∈ A, f i) * ∏ i ∈ ambient D \ A, g i := by
      apply sum_congr rfl
      intro A _
      by_cases h : R ⊆ A
      · rw [ite_eq_left h]
        unfold atomWeight
        congr 1
        apply prod_congr rfl
        intro i hi
        have hn : i ∉ R := fun he => (mem_sdiff.mp hi).2 (h he)
        simp [g,hn,f]
      · rw [ite_eq_right h]
        obtain ⟨i,hi,ha⟩ := not_subset.mp h
        rw [prod_eq_zero (mem_sdiff.mpr ⟨hr hi,ha⟩) (show g i = 0 by simp [g,hi]), mul_zero]
    _ = ∏ i ∈ ambient D, (f i + g i) := (Finset.prod_add _ _ _).symm
    _ = ∏ i ∈ R, (f i + g i) := (prod_subset hr (fun i _ h => by simp [g,h])).symm
    _ = _ := prod_congr rfl (fun i hi => by simp [f,g,hi])

end Rigidity
