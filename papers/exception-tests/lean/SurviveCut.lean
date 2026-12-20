import SurviveOrdinary
import SurviveSpecial

/-! Put the two cutoffs together. -/
namespace ShiftGap.Envelope
open Finset Real Orders Rankin Filter
open scoped Classical
noncomputable section

def regular (u : ℕ) := (Ioc 0 (4*(2^u)^2)).filter (fun q => Allowed q ∧ ¬ W q)
def cutoff (u : ℕ) := regular u ∪ special u
def reward (u : ℕ) : ℝ := low (2*u+2) / 2^(special u).card
def cost (u : ℕ) : ℝ := 3/2^u + specialCost u

variable {u q n B : ℕ} {s : Finset ℕ}
lemma regular_mem : q ∈ regular u ↔ Allowed q ∧ ¬W q ∧ q ≤ 4*(2^u)^2 := by
  simp only [regular,mem_filter,mem_Ioc]
  exact ⟨fun h => ⟨h.2.1,h.2.2,h.1.2⟩,fun h => ⟨⟨h.1.1.pos,h.2.2⟩,h.1,h.2.1⟩⟩

lemma regular_good (u : ℕ) : Good (regular u) := fun _ h => (regular_mem.mp h).1
lemma cut_good (u : ℕ) : Good (cutoff u) := by
  intro q h
  exact (mem_union.mp h).elim (regular_good u q) (fun a => (special_mem.mp a).1)

lemma cut_diff (u : ℕ) : cutoff u \ regular u = special u := by
  ext q
  simp only [cutoff,Finset.mem_sdiff,Finset.mem_union,regular_mem,special_mem]
  tauto

theorem cut_reward (up : 1 ≤ u) (nc : ¬Covers (cutoff u) n) :
    reward u ≤ fraction (cutoff u) n := by
  have a := survivor (cut_good u) (O:=regular u) subset_union_left
    (fun q hq => (regular_mem.mp hq).2.1) nc
  rw [cut_diff] at a
  refine le_trans (div_le_div_of_nonneg_right ?_ (by positivity)) a
  apply product_low (by omega) (regular_good u)
  intro q hq
  rw [pow_add,show (2:ℕ)^(2*u)=(2^u)^2 by rw [Nat.mul_comm,pow_mul],mul_comm]
  exact (regular_mem.mp hq).2.2

theorem cut_cost (size : ∀ j ≥ B, (special j).card ≤ j) (up : 6 ≤ u) (lb : B ≤ u)
    (hs : Good s) : ∑ q ∈ s \ cutoff u, density q ≤ cost u := by
  rw [← sum_filter_add_sum_filter_not (s \ cutoff u) (fun q => ¬ W q),cost]
  apply add_le_add
  · have big : 64 ≤ 2^u := Nat.pow_le_pow_right (by decide : 0 < 2) up
    rw [← Nat.cast_ofNat (R:=ℝ) (n:=2),← Nat.cast_pow]
    apply ordinary_tail big
    intro q hq
    obtain ⟨mem,no⟩ := mem_filter.mp hq
    obtain ⟨orig,out⟩ := mem_sdiff.mp mem
    have pr := hs q orig
    exact ⟨pr,lt_of_not_ge (fun t => out (mem_union_left _ (regular_mem.mpr ⟨pr,no,t⟩))),no⟩
  apply special_tail size lb
  intro q hq
  obtain ⟨mem,w⟩ := mem_filter.mp hq
  obtain ⟨orig,out⟩ := mem_sdiff.mp mem
  exact ⟨hs q orig,not_not.mp w,fun e => out (mem_union_right _ e)⟩

end
end ShiftGap.Envelope
