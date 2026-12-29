import Rigidity.CreditInputs
import Rigidity.SeparationProof

/-! A uniform multiplicative strictness margin for one fixed entropy flag.
Although there are infinitely many rational subspaces, their dimensions
and partitions of the finite bit alphabet have only finitely many values.
The margin may depend on the flag and on the endpoint b. -/

namespace Rigidity
open Finset Module
open scoped Classical
noncomputable section

variable {k r : ℕ}

def flagPrice (F : EntropyFlag k r) (W : Fin (r+1) → RowSpace k) (b : ℝ) : ℝ :=
  (∑ j, stageLength F b j * rankCost F W j) + b * rankCost F W (Fin.last r)

def flagPayment (F : EntropyFlag k r) (W : Fin (r+1) → RowSpace k) (b : ℝ) : ℝ :=
  ∑ j, stageLength F b j * cosetEntropy F W j

theorem flagPrice_lt_payment {F : EntropyFlag k r} {b : ℝ} (h : strictEntropy F b)
    {W : Fin (r+1) → RowSpace k} (hw : subflagTest F W)
    (hp : ∃ j, 0 < rankCost F W j) : flagPrice F W b < flagPayment F W b := by
  have hs := h.2.2 W hw hp
  unfold entropySurplus at hs
  simp only [mul_sub,sum_sub_distrib] at hs
  exact (add_comm _ _).trans_lt (lt_sub_iff_add_lt.mp hs)

theorem flagStage_pos {F : EntropyFlag k r} {b : ℝ} (h : strictEntropy F b)
    (i : Fin (r+1)) : 0 < stageLength F b i := by
  unfold stageLength
  apply sub_pos.mpr
  split
  · exact F.descending (show i < _ from Nat.lt_succ_self i.val)
  · exact h.2.1.trans_le (F.descending.antitone (Fin.le_last i))

theorem flagPrice_nonneg {F : EntropyFlag k r} {b : ℝ} (h : strictEntropy F b)
    (W : Fin (r+1) → RowSpace k) : 0 ≤ flagPrice F W b := by
  have hr (i : Fin (r+1)) : 0 ≤ rankCost F W i := Nat.cast_nonneg _
  exact add_nonneg (sum_nonneg fun i _ => mul_nonneg (flagStage_pos h i).le (hr i))
    (mul_nonneg h.1.le (hr _))

theorem flagPayment_nonneg {F : EntropyFlag k r} {b : ℝ} (h : strictEntropy F b)
    (W : Fin (r+1) → RowSpace k) : 0 ≤ flagPayment F W b :=
  sum_nonneg fun i _ => mul_nonneg (flagStage_pos h i).le (cosetEntropy_nonneg F W i)

/-- A finite superset of all pairs of prices and payments. Even relations
which cannot be obtained from rational subspaces can safely be included. -/
theorem flag_pairs_finite (F : EntropyFlag k r) (b : ℝ) :
    (Set.range (fun W => (flagPrice F W b,flagPayment F W b))).Finite := by
  let Code := Fin (r+1) → Fin (k+1) × (BitColumn k → BitColumn k → Prop)
  let read (c : Code) : ℝ × ℝ :=
    ((∑ j, stageLength F b j * ((c j).1.val : ℝ)) + b * ((c (Fin.last r)).1.val : ℝ),
     ∑ j, stageLength F b j * partitionEntropy (F.law j) (c j).2)
  refine (Set.finite_range read).subset ?_
  rintro _ ⟨W,rfl⟩
  have hl (j : Fin (r+1)) : finrank ℚ (F.V j) - finrank ℚ (W j) < k+1 := by
    have ht : finrank ℚ (F.V j) ≤ k := by
      simpa using (F.V j).finrank_le
    exact Nat.lt_succ_of_le ((Nat.sub_le _ _).trans ht)
  exact ⟨fun j => (⟨_,hl j⟩,fun x y => liftBits x - liftBits y ∈ W j),rfl⟩

theorem flag_margin {F : EntropyFlag k r} {b : ℝ} (h : fullStrictEntropy F b) :
    ∃ σ : ℝ, 0 < σ ∧ σ < 1 ∧ ∀ W, subflagTest F W →
      (1+σ) * flagPrice F W b ≤ (1-σ) * flagPayment F W b := by
  let margin (p : ℝ × ℝ) := if 0 ≤ p.1 ∧ p.1 < p.2 then
    (p.2-p.1) / (p.1+p.2) else 1
  have hpos (p : ℝ × ℝ) : 0 < margin p := by
    unfold margin
    split
    next hp => exact div_pos (sub_pos.mpr hp.2) (add_pos_of_nonneg_of_pos hp.1 (hp.1.trans_lt hp.2))
    exact zero_lt_one
  let pairs := (flag_pairs_finite F b).toFinset
  have hm (W : Fin (r+1) → RowSpace k) : (flagPrice F W b,flagPayment F W b) ∈ pairs :=
    by simpa only [pairs,Set.Finite.mem_toFinset] using
      (show (flagPrice F W b,flagPayment F W b) ∈ Set.range
        (fun U => (flagPrice F U b,flagPayment F U b)) from ⟨W,rfl⟩)
  obtain ⟨p,_,hp⟩ := exists_min_image pairs margin ⟨_,hm F.V⟩
  let σ := min (1/2) (margin p)
  have hσ : σ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  refine ⟨σ,lt_min (by norm_num) (hpos p),hσ,?_⟩
  intro W hw
  by_cases proper : ∃ j, 0 < rankCost F W j
  · have hc := flagPrice_lt_payment h.1 hw proper
    have hn := flagPrice_nonneg h.1 W
    have hh : σ ≤ margin (flagPrice F W b,flagPayment F W b) :=
      (min_le_right _ _).trans (hp _ (hm W))
    unfold margin at hh
    rw [ite_eq_left ⟨hn,hc⟩] at hh
    have he := (le_div_iff₀ (add_pos_of_nonneg_of_pos hn (hn.trans_lt hc))).mp hh
    linarith
  · have hz (j : Fin (r+1)) : rankCost F W j = 0 :=
      le_antisymm (le_of_not_gt fun e => proper ⟨j,e⟩) (Nat.cast_nonneg _)
    have hz' : flagPrice F W b = 0 := by simp [flagPrice,hz]
    rw [hz',mul_zero]
    exact mul_nonneg (sub_nonneg.mpr hσ.le) (flagPayment_nonneg h.1 W)

end
end Rigidity
