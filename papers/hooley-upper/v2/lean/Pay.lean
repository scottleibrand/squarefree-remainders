import TestMass
import Separated
open Real MeasureTheory StickFour Peaks Set
noncomputable section
namespace Dual
def good : Set State := {z | ∃ y : ℚ, 1.262 * peak z.2 < score weights z.2 z.1 y}
def pay := good.indicator peakSq

theorem pay_safe : Safe pay := by
  apply peak_safe.mask
  simp only [good,ofPred_exists]
  apply MeasurableSet.iUnion
  intro y
  apply measurableSet_lt (measurable_const.mul (peak_m.comp measurable_snd))
  suffices ∀ l : Weights, Measurable fun z : State => score l z.2 z.1 y from this _
  intro l
  induction l with
  | nil => simp [score]
  | cons a l ih =>
    simp only [score,List.map_cons,List.sum_cons] at *
    refine Measurable.add ?_ ih
    refine measurable_const.mul (Measurable.div_const (Measurable.add ?_ ?_) _)
    all_goals apply Continuous.measurable; fun_prop

lemma vanishes {s p x : ℝ} (hs : 0 < s) (gap : s < p) (hx : x ∈ Icc (0:ℝ) s)
    {g : Curve} (supp : ∀ y ∉ Icc (0:ℝ) s, g y = 0) :
    ∀ n : ℕ, (shift p g (x-n*p)+shift p g (x+(n+1)*p))/2 =
        if n = 0 then g x/2 else 0 := by
  intro n
  rw [shift_eval,shift_eval]
  rcases hx with ⟨l,r⟩
  by_cases h : n = 0
  · subst n
    simp [supp (x-p) (by intro u; linarith [u.1]),supp (x+p) (by intro u;linarith [u.2])]
  have hn : (1:ℝ) ≤ n := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr h)
  have hm := mul_le_mul_of_nonneg_right hn (show 0 ≤ p by linarith)
  rw [ite_eq_right h]
  repeat' first | rw [supp _ (by intro u; rcases u with ⟨a,b⟩;linarith)] 
  norm_num

theorem pays {s p : ℝ} (hs : 0 < s) (gap : s < p) {z : State} {b : ℝ}
    (hz : z.1 ≤ s) (h : Box z.2 b) (supp : ∀ y ∉ Icc (0:ℝ) s, z.2 y = 0) :
    pay (put p z) = peakSq (put p z) := by
  by_cases hg : put p z ∈ good
  · exact indicator_of_mem hg _
  rw [pay,indicator_of_notMem hg,peakSq]
  have e := h.shift_disjoint supp gap
  have d : peak z.2 ≤ 0.9999 * peak z.2 := by
    apply max_le (by linarith [h.to_peak.nn])
    apply ciSup_le
    intro y
    by_cases hy : (y:ℝ) ∈ Icc (0:ℝ) s
    · have r : score weights (shift p z.2) p y ≤ 1.262 * peak (shift p z.2) := by
        apply le_of_not_gt
        intro he
        apply hg
        refine ⟨y,?_⟩
        simpa only [put,max_eq_left (hz.trans gap.le)] using he
      simp only [weights,score,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
        vanishes hs gap hy supp] at r
      norm_num at r
      linarith only [r,e,h.to_peak.nn]
    · rw [supp _ hy];linarith [h.to_peak.nn]
  change 0 = peak (shift p z.2)^2
  rw [show peak (shift p z.2) = 0 by linarith [h.to_peak.nn]]
  ring

lemma charge_eq : charge 1 (restrictMax (Ioi (1/2)) pay) =
    ∫ p in Ioo (1/2:ℝ) 1, (1-p)*moment/p := by
  have u := (largest (s:=1) (by norm_num) pay_safe (A:=Ioi (1/2)) measurableSet_Ioi (δ:=1/2)
    (by norm_num) (fun _ hp => le_of_lt hp)).1
  have e : Ioi (1/2:ℝ) ∩ Ioo (0:ℝ) 1 = Ioo (1/2) 1 := by
    ext p; simp only [mem_inter_iff,mem_Ioi,mem_Ioo]
    exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,by linarith [h.1],h.2⟩⟩
  rw [u,e]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro p hp
  have hs := sub_pos.mpr hp.2
  have gap : 1-p < p := by linarith [hp.1]
  dsimp only
  rw [leading,← separate_charge hs gap]
  congr 2
  unfold charge
  congr 1
  apply integral_congr_ae
  filter_upwards [state_box hs] with ω h
  have l := (state_range hs ω).2
  simp only [before,ite_eq_left (l.trans gap.le),pays hs gap l h.1 h.2.1]
lemma reward : charge 1 (restrictMax (Ioi (1/2)) pay) =
    (log 2 - 1/2)*moment := by
  have l : (1/2:ℝ) ≤ 1 := by norm_num
  have i : IntervalIntegrable (fun p : ℝ => p⁻¹) volume (1/2) 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le l]
    exact continuousOn_id.inv₀ fun p hp => ne_of_gt (by change 0 < p; linarith [hp.1])
  rw [charge_eq]
  have e : (∫ p in Ioo (1/2:ℝ) 1, (1-p)*moment/p) =
      ∫ p in Ioo (1/2:ℝ) 1, (p⁻¹-1)*moment := by
    apply setIntegral_congr_fun measurableSet_Ioo
    intro p hp
    have h : 0 < p := by linarith [hp.1]
    field_simp
  rw [e,integral_mul_const,←integral_Ioc_eq_integral_Ioo,←intervalIntegral.integral_of_le l,
    intervalIntegral.integral_sub i intervalIntegrable_const,integral_inv_of_pos (by norm_num)
      (by norm_num),intervalIntegral.integral_const,smul_eq_mul]
  norm_num
#print axioms reward
end Dual
