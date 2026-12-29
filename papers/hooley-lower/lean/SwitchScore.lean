import CenterScore

/-! Signed difference between the center and deletion after a first mark p.
The sign is the one used to restore the center. -/
noncomputable section
open MeasureTheory Set Filter Topology StickFour
namespace Peaks

def restore (p : ℝ) (z : State) := middle (put p z) - peakSq z / 4

lemma middle_safe : Safe middle := by
  refine ⟨((ContinuousMap.measurable_eval _).comp measurable_snd).mul
    ((ContinuousMap.measurable_eval _).comp measurable_snd),fun z B h => ?_⟩
  unfold middle cross
  rw [← sq,Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (h _).1 (h _).2 _

lemma restore_safe (p : ℝ) : Safe (restore p) := by
  refine ⟨(middle_safe.join p).meas.sub (peak_safe.meas.div_const _),fun z B h => ?_⟩
  have a := (middle_safe.join p).cap z B h
  have b := peak_safe.cap z B h
  rw [Real.norm_eq_abs,abs_le] at a b
  have n : 0 ≤ middle (put p z) := mul_self_nonneg _
  have m : 0 ≤ peakSq z := sq_nonneg _
  rw [restore,Real.norm_eq_abs,abs_le]
  constructor <;> linarith

lemma charge_restore {s : ℝ} (hs : 0 < s) (p : ℝ) (G : State → State)
    (a : Safe (fun z => middle (put p (G z)))) (b : Safe (fun z => peakSq (G z))) :
    charge s (fun z => restore p (G z)) =
      charge s (fun z => middle (put p (G z))) - charge s (fun z => peakSq (G z))/4 := by
  unfold charge restore
  rw [integral_sub (a.integrable hs) ((b.integrable hs).div_const _),integral_div]
  ring

theorem first_restore {p : ℝ} (hp : p ∈ Ioo (0:ℝ) 1) :
    4*charge (1-p) (restore p) = 12*max 0 (1-2*p) - (1-p)*moment := by
  have u := charge_restore (sub_pos.mpr hp.2) p (fun z => z)
    (middle_safe.join p) peak_safe
  rw [u,charge_peak (sub_pos.mpr hp.2),mul_sub,center_single hp]
  ring

lemma remove_order {s q : ℝ} (hs : 0 < s) (h : s ≤ q) (F : State → ℝ) :
    charge s (before q F) = charge s (fun z => F (put q z)) := by
  unfold charge
  congr 1
  apply integral_congr_ae
  filter_upwards with ω
  rw [before,ite_eq_left ((state_range hs ω).2.trans h)]

theorem second_restore {p q : ℝ} (hp : p ∈ Ioo (0:ℝ) 1)
    (hq : q ∈ Ioo ((1-p)/2) (1-p)) :
    4*leading (1-p) (restore p) q =
      (12*max 0 (1-2*max p q) - (1-p-q)*moment)/q := by
  have hs := sub_pos.mpr hq.2
  have gap : 1-p-q < q := by linarith [hq.1]
  have pk := separate_charge hs gap
  rw [remove_order hs gap.le] at pk
  have c := center_double (p:=p) (q:=q) hs (by ring) (by linarith [hp.1])
  rw [leading,remove_order hs gap.le,charge_restore hs p (put q)
    ((middle_safe.join p).join q) (peak_safe.join q),← pk,← c]
  ring

#print axioms first_restore
#print axioms second_restore
end Peaks
