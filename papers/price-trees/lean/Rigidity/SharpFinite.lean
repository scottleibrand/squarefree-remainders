import Rigidity.SharpLoad
import Rigidity.Multiplicity
import Rigidity.SeparationProof

namespace Rigidity
open Real Finset SharpBeta
open scoped Classical
noncomputable section

theorem sharp_two_gap : separationThreshold 2 / beta 2 ≤ sharpUniform := by
  obtain ⟨G,hG⟩ := twoRows_fullStrict_witness
  have hb : 8/100 ≤ beta 2 :=
    le_csSup (s := {c | fgkGood 2 c}) ⟨1,fun _ h => h.1.le⟩
      (tree_to_fgk (full_strict_transfer 2 (by decide) 0 G _ hG))
  rw [separationThreshold_two,div_le_iff₀ (by linarith : 0 < beta 2),sharpUniform]
  linarith

variable {k : ℕ} {a r c m : ℝ}

/-- Prices and charges in the four nonexceptional cases of sharp.tex. -/
inductive SharpCharge (m r c : ℝ) : Prop where
  | branch (hm : m = log 2) (hr : ratio ≤ r)
      (hc : c ≤ r + (1+sharpB*(r-ratio))/2)
  | second (hm : m = log 2) (hr : 3 ≤ r)
      (hc : c ≤ r + 1/2 + log 3 - 1)
  | only (hm : m = 1/2) (hr : 286/100 ≤ r)
      (hc : c ≤ r + 1 + sharpB*(r-ratio)/2)
  | move (hm : m = log 2) (hr : 286/100 ≤ r) (hc : c ≤ sharpU/ratio + sharpJ)

theorem SharpCharge.saving (h : SharpCharge m r c) :
    c ≤ sharpUniform * sharpSaving m r := by
  cases h with
  | branch hm hr hc => rw [hm]; exact hc.trans (sharp_branch_load hr)
  | second hm hr hc => rw [hm]; exact hc.trans (sharp_second_load hr)
  | only hm hr hc => rw [hm]; exact hc.trans (sharp_only_load hr)
  | move hm hr hc => rw [hm]; exact hc.trans (sharp_move_load hr)

/-- Summing the stage bounds requires a single timetable with length at
least a for the final stage, including when earlier stages have length zero. -/
theorem sharp_final_stage {w P : Fin k → ℝ} {j : Fin k} {D : ℝ}
    (hw : ∀ i, 0 ≤ w i) (ht : ∑ i, w i = 1)
    (h : 0 ≤ ∑ i, w i * P i) (hp : ∀ i, P i ≤ 1)
    (hj : P j ≤ 1-D) (ha : a ≤ w j) (hd : 0 ≤ D) : a*D ≤ 1 := by
  have hu : w j*(1-P j) ≤ ∑ i, w i*(1-P i) :=
    single_le_sum (f := fun i => w i*(1-P i))
      (fun i _ => mul_nonneg (hw i) (sub_nonneg.mpr (hp i))) (mem_univ j)
  simp only [mul_sub,mul_one,sum_sub_distrib,ht] at hu
  linarith [mul_le_mul_of_nonneg_right ha hd,mul_le_mul_of_nonneg_left hj (hw j)]

theorem sharp_of_charges {s : Finset (Slot k)} {p r c m : Prices k} {C D : ℝ}
    (ha : 0 ≤ a) (hc : 0 ≤ C) (hb : 1/(1+C) ≤ beta k)
    (hp : ∀ i ∈ s, 0 ≤ p i) (ht : ∀ i ∈ s, SharpCharge (m i) (r i) (c i))
    (hl : 1+C ≤ ∑ i ∈ s, p i * c i)
    (hs : ∑ i ∈ s, p i * sharpSaving (m i) (r i) ≤ D) (hw : a*D ≤ 1) :
    a ≤ sharpUniform * beta k := by
  have hu : 0 ≤ sharpUniform := by unfold sharpUniform; norm_num
  have hh : 1+C ≤ sharpUniform * D := by
    apply le_trans hl
    apply le_trans _ (mul_le_mul_of_nonneg_left hs hu)
    rw [mul_sum]
    exact sum_le_sum fun i hi => by
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (ht i hi).saving (hp i hi)
  apply le_trans _ (mul_le_mul_of_nonneg_left hb hu)
  rw [←mul_div_assoc,mul_one,le_div_iff₀ (by linarith : 0 < 1+C)]
  linarith [mul_le_mul_of_nonneg_left hh ha,mul_le_mul_of_nonneg_left hw hu]

end
end Rigidity
