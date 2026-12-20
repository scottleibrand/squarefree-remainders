import BranchPattern
import Mathlib.Analysis.PSeries

/-! A stopped product tree can count ordered choices of fresh primes
at every exponent σ > 1. Scale a fixed finite set of large weights once. -/
namespace ShiftGap.Rankin
open Finset Real Filter Branch
noncomputable section
open scoped Classical

def w (σ : ℝ) (q : ℕ) := 1 / (q:ℝ)^σ
def cost (F : Finset ℕ) := 2*(F.card:ℝ) + 1
def discount (F : Finset ℕ) (q : ℕ) := if q ∈ F then cost F else 1
def fund (F s : Finset ℕ) := (cost F)^(F \ s).card
def bill (F : Finset ℕ) (σ : ℝ) (s : Finset ℕ) := w σ (P s) * fund F s
def good (F : Finset ℕ) (σ : ℝ) :=
  ∀ S : Finset ℕ, (∀ q ∈ S, 0 < q) → ∑ q ∈ S, w σ q / discount F q ≤ 1

lemma cost_one (F : Finset ℕ) : 1 ≤ cost F := by
  unfold cost
  linarith [Nat.cast_nonneg (α:=ℝ) F.card]

lemma cost_pos (F : Finset ℕ) : 0 < cost F := zero_lt_one.trans_le (cost_one _)

lemma discount_pos (F : Finset ℕ) (q : ℕ) : 0 < discount F q := by
  unfold discount
  split
  · exact cost_pos _
  norm_num

lemma fund_one (F s : Finset ℕ) : 1 ≤ fund F s := one_le_pow₀ (cost_one _)

lemma bill_nn (F : Finset ℕ) (σ : ℝ) (s : Finset ℕ) : 0 ≤ bill F σ s :=
  mul_nonneg (by unfold w;positivity) (zero_le_one.trans (fund_one ..))

lemma fund_insert (F : Finset ℕ) {q : ℕ} {s : Finset ℕ} (h : q ∉ s) :
    fund F (insert q s) * discount F q = fund F s := by
  unfold fund discount
  rw [sdiff_insert]
  split
  next mem =>
    have eq := mem_sdiff.mpr ⟨mem,h⟩
    have pos : 0 < (F \ s).card := card_pos.mpr ⟨_,eq⟩
    rw [card_erase_of_mem eq,← pow_succ, Nat.sub_add_cancel pos]
  next nm => rw [erase_eq_of_notMem (by simp [nm]),mul_one]

lemma bill_insert (F : Finset ℕ) (σ : ℝ) {s : Finset ℕ} {q : ℕ} (h : q ∉ s) :
    bill F σ (insert q s) = bill F σ s * (w σ q / discount F q) := by
  have eq : P (insert q s) = q * P s := prod_insert h
  rw [bill,bill,eq,← fund_insert F h]
  have hp := discount_pos F q
  unfold w
  rw [Nat.cast_mul,Real.mul_rpow (by positivity) (by positivity),one_div, one_div,one_div,
    mul_inv_rev, div_eq_mul_inv]
  calc
    _ = ((P s:ℝ)^σ)⁻¹ * ((q:ℝ)^σ)⁻¹ * fund F (insert q s) *
        (discount F q * (discount F q)⁻¹) := by rw [mul_inv_cancel₀ hp.ne',mul_one]
    _ = _ := by ring

lemma small_tail {σ : ℝ} (h : 1 < σ) :
    ∃ F : Finset ℕ, ∀ S : Finset ℕ, ∑ q ∈ S \ F, w σ q ≤ 1/2 := by
  have su : Summable (w σ) := Real.summable_one_div_nat_rpow.mpr h
  let W := ∑' q, w σ q
  have pick : ∀ᶠ F : Finset ℕ in atTop, W-1/2 < ∑ q ∈ F, w σ q :=
    (tendsto_order.mp su.hasSum).1 _ (by change W-1/2 < W;linarith)
  obtain ⟨F,small⟩ := pick.exists
  refine ⟨F, fun S => ?_⟩
  have bound : ∑ q ∈ S \ F, w σ q + ∑ q ∈ F, w σ q ≤ W := by
    rw [← sum_union sdiff_disjoint]
    exact su.sum_le_tsum _ (fun _ _ => by unfold w;positivity)
  linarith

theorem exists_good {σ : ℝ} (h : 1 < σ) : ∃ F : Finset ℕ, good F σ := by
  obtain ⟨F,tail⟩ := small_tail h
  refine ⟨F, fun S pos => ?_⟩
  have hd := cost_pos F
  rw [← sum_inter_add_sum_sdiff S F]
  have small : ∑ q ∈ S ∩ F, w σ q / discount F q ≤ 1/2 := by
    calc
      _ ≤ ∑ _q ∈ S ∩ F, 1 / cost F := by
        apply sum_le_sum
        intro q hq
        rw [discount,ite_eq_left (mem_inter.mp hq).2]
        apply div_le_div_of_nonneg_right _ hd.le
        exact one_div_le_one_div_of_le one_pos (one_le_rpow
          (by exact_mod_cast pos q (mem_inter.mp hq).1) (by linarith)) |>.trans (by simp)
      _ = ((S ∩ F).card:ℝ) / cost F := by rw [sum_const,nsmul_eq_mul,mul_one_div]
      _ ≤ 1/2 := by
        rw [div_le_iff₀ hd]
        have count : ((S ∩ F).card:ℝ) ≤ F.card := by exact_mod_cast card_le_card inter_subset_right
        unfold cost
        linarith
  have large : ∑ q ∈ S \ F, w σ q / discount F q ≤ 1/2 := by
    apply le_trans _ (tail S)
    exact sum_le_sum (fun q hq => by rw [discount,ite_eq_right (mem_sdiff.mp hq).2,div_one])
  linarith

theorem conservation {σ : ℝ} {F S s : Finset ℕ} (ok : good F σ)
    (un : ∀ q ∈ S, 0 < q ∧ q ∉ s) :
    ∑ q ∈ S, bill F σ (insert q s) ≤ bill F σ s := by
  apply le_trans _ (mul_le_of_le_one_right (bill_nn _ _ _) (ok S (fun q hq => (un q hq).1)))
  rw [mul_sum]
  exact sum_le_sum (fun q hq => le_of_eq (bill_insert _ _ (un q hq).2))

@[simp] lemma empty (F : Finset ℕ) (σ : ℝ) :
    bill F σ ∅ = cost F ^ F.card := by simp [bill,w,P,fund]

end
end ShiftGap.Rankin
