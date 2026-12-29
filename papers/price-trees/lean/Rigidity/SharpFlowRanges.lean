import Rigidity.SharpFlowTotal
import Rigidity.SharpFinite
namespace Rigidity
open Real Finset SharpBeta
open scoped Classical
noncomputable section

variable {k : ℕ} {L : SplitRows k} {p : Prices k} {τ : Equiv.Perm (Slot k)}
  {v w u i j : Slot k}


structure SharpRanges (L : SplitRows k) (τ : Equiv.Perm (Slot k)) (p : Prices k) : Prop where
  pos : ∀ i, 0 < p i
  lo : ∀ i j, directSplit L i j → ratio ≤ p j / p i
  hi : ∀ i j, directSplit L i j → p j / p i ≤ sharpU
  step : ∀ {i j l}, directSplit L i j → directSplit L j l →
    ratio + ratio * p i / (3 * p j) ≤ p l / p j
  later : ∀ {v w u}, directSplit L v w → directSplit L v u → v.val = 0 →
    w ∈ bottomSet L → u ∈ bottomSet L → τ u < τ w → 3 < p w / p v

def sharpRewardBound (L : SplitRows k) (w : Slot k) : ℝ :=
  if (∃ v, sharpSole L v w) ∧ ¬ ∃ v u, sharpMove L w v u then 1/2 else log 2

def sharpTerminal (L : SplitRows k) (τ : Equiv.Perm (Slot k)) (p : Prices k)
    (w : Slot k) := sharpAdjusted L p w + sharpIn L τ p w

theorem SharpRanges.strong (H : SharpRanges L τ p) (hu : directSplit L u v)
    (hv : directSplit L v w) : 286/100 ≤ p w / p v := by
  apply sharp_ratio_step.trans
  refine le_trans (add_le_add_right ?_ _) (H.step hu hv)
  have h₀ := H.pos u
  have h₁ := H.pos v
  have h₂ : 0 < sharpU := by linarith [H.hi u v hu,H.lo u v hu,ratio_lower]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h := (div_le_iff₀ h₀).mp (H.hi u v hu)
  linarith [mul_le_mul_of_nonneg_left h ratio_pos.le]

theorem SharpRanges.credit (H : SharpRanges L τ p) (hu : directSplit L u v)
    (hv : directSplit L v w) :
    sharpJ * p u / p v ≤ sharpB * (p w / p v - ratio) := by
  have hb : 0 ≤ sharpB := by
    rw [sharpB]; exact div_nonneg (by norm_num) (by linarith [ratio_lower])
  have h : sharpJ * p u / p v = sharpB * (ratio * p u / (3*p v)) := by
    rw [sharpB,sharpJ]
    ring
  rw [h]
  exact mul_le_mul_of_nonneg_left (by linarith [H.step hu hv]) hb

theorem SharpRanges.charge (H : SharpRanges L τ p) (hv : directSplit L v w) :
    sharpInput L p v / p v ≤ sharpB * (p w / p v - ratio) := by
  have h : 0 ≤ sharpB := by
    rw [sharpB]; exact div_nonneg (by norm_num) (by linarith [ratio_lower])
  by_cases hr : v.val = 0
  · rw [sharpInput_root hr,zero_div]
    exact mul_nonneg h (sub_nonneg.mpr (H.lo v w hv))
  obtain ⟨u,hu⟩ := lowerOrder_parent (Nat.pos_of_ne_zero hr) L
  rw [sharpInput_direct hu]
  exact le_trans (div_le_div_of_nonneg_right
    (mul_le_of_le_one_left (mul_nonneg (by linarith [sharp_J_lb]) (H.pos u).le)
      sharpShare_bounds.2) (H.pos v).le) (H.credit hu hv)

theorem SharpRanges.movecost (H : SharpRanges L τ p) (hu : directSplit L u v) :
    sharpU * p u / p v ≤ sharpU/ratio := by
  have h₁ := H.pos v
  have h₂ : 0 < sharpU := by linarith [H.hi u v hu,H.lo u v hu,ratio_lower]
  rw [div_le_div_iff₀ h₁ ratio_pos]
  linarith [mul_le_mul_of_nonneg_left ((le_div_iff₀ (H.pos u)).mp (H.lo u v hu)) h₂.le]

end
end Rigidity
