import Disintegrate
import PairLaw

/-! On the separated region the peak is exactly halved. This supplies the
deletion charge used for both orderings of the second mark. -/
noncomputable section
open MeasureTheory Set Filter Topology StickFour
namespace Peaks

def peakSq (z : State) := peak z.2 ^ 2

lemma peak_safe : Safe peakSq := by
  refine ⟨(peak_m.comp measurable_snd).pow_const _,fun z B h => ?_⟩
  rw [peakSq,Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ h.to_peak.nn h.upper 2

lemma charge_peak {s : ℝ} (hs : 0 < s) : charge s peakSq = s*moment := by
  have e : (fun ω => peakSq (state s ω)) =ᵐ[sticks] fun ω => Hooley.maximum ω^2 / s^2 := by
    filter_upwards [state_box hs] with ω h
    rw [peakSq,h.2.2,div_pow]
  rw [charge, integral_congr_ae e,integral_div,moment]
  field_simp

lemma separate_charge {s p : ℝ} (hs : 0 < s) (gap : s < p) :
    4 * charge s (before p peakSq) = s*moment := by
  rw [←charge_peak hs,← scale_charge]
  unfold charge
  congr 1
  apply integral_congr_ae
  filter_upwards [state_box hs] with ω h
  have l := (state_range hs ω).2.trans gap.le
  have e := h.1.shift_disjoint h.2.1 gap
  rw [before,ite_eq_left l,peakSq,peakSq]
  change 4*peak (shift p (state s ω).2)^2 = peak (state s ω).2^2
  rw [← e]; ring

theorem peak_tail {s a : ℝ} (hs : 0 < s) (ha : s/2 ≤ a) :
    charge s (restrictMax (Ioi a) peakSq) =
      ∫ p in Ioo a s, (s-p)*moment/p := by
  have u := (largest hs peak_safe measurableSet_Ioi (δ:=a) (by linarith)
    (fun _ hp => le_of_lt hp)).1
  have e : Ioi a ∩ Ioo (0:ℝ) s = Ioo a s := by
    ext p; simp only [mem_inter_iff,mem_Ioi,mem_Ioo]
    exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,by linarith [h.1],h.2⟩⟩
  rw [u,e]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro p hp
  rw [leading,separate_charge (sub_pos.mpr hp.2) (by linarith [hp.1])]

#print axioms peak_tail
end Peaks
