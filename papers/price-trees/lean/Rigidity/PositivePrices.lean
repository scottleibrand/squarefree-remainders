import Rigidity.StrictRange
import Rigidity.PressStatic

namespace Rigidity
open Finset
open scoped Classical
noncomputable section
variable {k : ℕ}

variable {L : SplitRows k} {p q : Prices k} {w : Fin k → ℝ} {b : ℝ}

/-- The open cone as used in the integral formulation of br:program.
Only immediate parent-child inequalities are imposed. -/
def positiveProgram (L : SplitRows k) (w : Fin k → ℝ) (b : ℝ) :=
  0 ≤ b ∧ b < 1 ∧ (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1-b ∧
  ∀ p : Prices k, (∀ v, 0 < p v) → (∀ i j, directSplit L i j → 7/5 * p i ≤ p j) →
    ∑ v, p v * splitTime w b v ≤ ∑ i, w i * splitPressure L i.val p

theorem sorted_maximum (L : SplitRows k) (n : ℕ) (p : Prices k) :
    ∃ π : Equiv.Perm (Slot k), (∀ v u, p v < p u → π v < π u) ∧
      ∃ q ∈ splitLaws L n, splitPressure L n p = ∑ i, p i * splitGradient L n π q i := by
  obtain ⟨_,hg,e⟩ := splitPressure_max L n p
  obtain ⟨π,q,hq,rfl⟩ := Set.mem_iUnion.mp hg
  obtain ⟨σ,hs,he⟩ := sorted_response hq (π := π) (p := p) e.symm
  exact ⟨σ,hs,q,hq,by rwa [he]⟩

theorem pressure_homogeneous (L : SplitRows k) (n : ℕ) {t : ℝ} (ht : 0 ≤ t)
    (he : ∀ v, q v = t * p v) : splitPressure L n q = t * splitPressure L n p := by
  obtain ⟨f,hf,ef⟩ := splitPressure_max L n p
  obtain ⟨g,hg,eg⟩ := splitPressure_max L n q
  have eq (g : Prices k) : (∑ i, q i * g i) = t * ∑ i, p i * g i := by
    simp only [he,mul_assoc,mul_sum]
  exact le_antisymm ((eg.trans (eq g)).trans_le
    (mul_le_mul_of_nonneg_left (splitPressure_support L n p hg) ht))
    (by rw [ef,← eq]; exact splitPressure_support L n q hf)

theorem open_program_iff (hk : 2 ≤ k) :
    positiveProgram L w b ↔ splitProgram L w b := by
  constructor
  · rintro ⟨hb,hu,hw,hs,h⟩
    refine ⟨hb,hu,hw,hs,pressExtend hk (by fun_prop)
      (continuous_finsetSum _ fun i _ => continuous_const.mul (splitPressure_continuous L i.val))
      (fun p hp ht => h _ ht fun i j hij => hp.2 _ _ hij.1)⟩
  rintro ⟨hb,hu,hw,hs,h⟩
  refine ⟨hb,hu,hw,hs,?_⟩
  intro p hp hc
  let t := ∑ v, p v
  have ht : 0 < t := sum_pos (fun v _ => hp v) ⟨⟨0,by omega⟩,mem_univ _⟩
  let q (v) := p v * t⁻¹
  have hq : q ∈ conePrices L := by
    rw [← flowPrices_eq]
    refine ⟨⟨fun v => mul_nonneg (hp v).le (inv_nonneg.mpr ht.le),?_⟩,?_⟩
    · exact (sum_mul ..).symm.trans (mul_inv_cancel₀ ht.ne')
    intro v j hj
    unfold q
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hc _ _ hj) (inv_nonneg.mpr ht.le)
  have he (v) : p v = t * q v := by unfold q; rw [mul_left_comm,mul_inv_cancel₀ ht.ne',mul_one]
  have hd := mul_le_mul_of_nonneg_left (h q hq) ht.le
  simp only [he,pressure_homogeneous L _ ht.le he,mul_assoc,mul_left_comm (w _) t,← mul_sum]
  exact hd

theorem closed_range_of_pressure (hk : 2 ≤ k) (he : pressureUpper k) :
    {b | ∃ (L : SplitRows k) (w : Fin k → ℝ), canonicalRows L ∧ positiveProgram L w b} =
      Set.Icc 0 (beta k) := by
  ext b
  constructor
  · rintro ⟨L,w,hc,h⟩
    exact ⟨h.1,program_le_beta hk (pressure_recovery hk) hc ((open_program_iff hk).mp h)⟩
  rintro ⟨hb,hb'⟩
  obtain ⟨L,hc,e⟩ := (optimal_tree hk he (pressure_recovery hk)).1
  obtain ⟨w,hw⟩ := (program_iff_endpoint L hk hb).mpr (hb'.trans_eq e.symm)
  exact ⟨L,w,hc,(open_program_iff hk).mpr hw⟩

theorem scaled_strict_of_pressure (hk : 2 ≤ k) (he : pressureUpper k)
    (hs : b ∈ strictSplitEndpoints k) :
    ∃ (r : ℕ) (F : EntropyFlag k r) (L : SplitRows k), prefixRows L F.V ∧ fullStrictEntropy F b := by
  rw [strict_range_of_pressure hk he] at hs
  obtain ⟨u,hu,hu'⟩ := exists_between hs.2
  obtain ⟨m,G,M,hg,hf,hf'⟩ := (show u ∈ strictSplitEndpoints k by
    rw [strict_range_of_pressure hk he]; exact ⟨hs.1.trans hu,hu'⟩)
  have ha : b/u ∈ Set.Ioo (0:ℝ) 1 :=
    ⟨div_pos hs.1 hf.1,(div_lt_one hf.1).mpr hu⟩
  have ht := shrink_strict ha hf
  rw [div_mul_cancel₀ _ hf.1.ne'] at ht
  exact ⟨m,shrinkFlag G _ ha,M,hg,ht,
    (mul_le_of_le_one_right ha.1.le (G.timeRange 0).2).trans_lt ha.2,
    prefix_separating_top hg hf'⟩

end
end Rigidity
