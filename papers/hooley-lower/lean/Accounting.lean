import SwitchScore

/-! Conditional budget after the first piece. The unrestricted restoration
cost is subtracted only once. On every switched pair all of the residual
peak-minus-center remains available for subsequent improvements. -/
noncomputable section
open MeasureTheory Set Filter Topology StickFour
namespace Peaks

def gain (z : State) := peakSq z - middle z

lemma gain_bounds (z : State) {B : ℝ} (hz : Box z.2 B) :
    0 ≤ gain z ∧ gain z ≤ B^2 := by
  have hp : peakSq z ≤ B^2 := (le_abs_self _).trans (by
    rw [← Real.norm_eq_abs]; exact peak_safe.cap z B hz)
  have um : middle z ≤ peakSq z := by
    unfold middle cross peakSq
    rw [← sq]
    exact pow_le_pow_left₀ (hz _).1 (hz.top _) _
  have lm : 0 ≤ middle z := mul_self_nonneg _
  unfold gain
  constructor <;> linarith

lemma gain_safe : Safe gain := by
  refine ⟨peak_safe.meas.sub middle_safe.meas,fun z B hz => ?_⟩
  rw [Real.norm_of_nonneg (gain_bounds z hz).1]
  exact (gain_bounds z hz).2

lemma initial_gain : charge 1 gain = moment - 3 := by
  have a := charge_peak zero_lt_one
  have b := kernel_value zero_lt_one (1/2) (1/2)
  change charge 1 middle = _ at b
  norm_num [roof] at a b
  unfold charge at *
  unfold gain
  rw [integral_sub (peak_safe.integrable zero_lt_one) (middle_safe.integrable zero_lt_one),
    mul_sub,a,b]

lemma keep_gain (p : ℝ) (z : State) {B : ℝ} (hz : Box z.2 B) :
    0 ≤ gain (put p z) + restore p z := by
  have l := hz.shift_lower p
  have k := pow_le_pow_left₀ hz.to_peak.nn l 2
  unfold gain restore peakSq
  change 0 ≤ peak (shift p z.2)^2 - _ + (_ - peak z.2^2/4)
  linarith

def recover (p : ℝ) (S : Set ℝ) := restrictMax S (fun z => gain (put p z))

lemma recovery_account (p : ℝ) (S : Set ℝ) (inc : S ⊆ Iic p)
    (z : State) {B : ℝ} (hz : Box z.2 B) :
    restrictMax (Ioi p ∪ S) (restore p) z + recover p S z ≤
      before p gain z + restore p z := by
  rcases le_or_gt z.1 p with a|a
  · by_cases b : z.1 ∈ S
    · rw [before,ite_eq_left a,restrictMax,indicator_of_mem (show z.1 ∈ Ioi p ∪ S from Or.inr b),
        recover,restrictMax,indicator_of_mem b,add_comm]
    have c : z.1 ∉ Ioi p ∪ S := not_or.mpr ⟨not_lt.mpr a,b⟩
    rw [before,ite_eq_left a,restrictMax,indicator_of_notMem c,
      recover,restrictMax,indicator_of_notMem b,zero_add]
    exact keep_gain p z hz
  have c : z.1 ∉ S := fun u => a.not_ge (inc u)
  have d : z.1 ∈ Ioi p ∪ S := Or.inl a
  rw [before,ite_eq_right a.not_ge,restrictMax,indicator_of_mem d,
    recover,restrictMax,indicator_of_notMem c,zero_add,add_zero]

lemma recover_safe {S : Set ℝ} (p : ℝ) (hS : MeasurableSet S) :
    Safe (recover p S) := (gain_safe.join p).restrict hS

lemma budget_at {s : ℝ} (hs : 0 < s) {p : ℝ} {S : Set ℝ}
    (hS : MeasurableSet S) (inc : S ⊆ Iic p) :
    charge s (restrictMax (Ioi p ∪ S) (restore p)) + charge s (recover p S) ≤
      charge s (before p gain) + charge s (restore p) := by
  have i := ((restore_safe p).restrict ((measurableSet_Ioi (a:=p)).union hS)).integrable hs
  have j := (recover_safe p hS).integrable hs
  have k := (gain_safe.beforeS p).integrable hs
  have l := (restore_safe p).integrable hs
  unfold charge
  rw [← mul_add,← mul_add,← integral_add i j,← integral_add k l]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg hs.le _)
  apply integral_mono_ae (intAdd i j) (intAdd k l)
  filter_upwards [state_box hs] with ω hw
  exact recovery_account p S inc _ hw.1

def compensation (p q : ℝ) :=
  (12*max 0 (1-2*max p q) - (1-p-q)*moment)/q

theorem switched {p : ℝ} (hp : p ∈ Ioo (1/3:ℝ) 1)
    {S : Set ℝ} (hS : MeasurableSet S) (inc : S ⊆ Iic p)
    (sep : S ⊆ Ioi ((1-p)/2)) :
    (1-p)*moment - 12*max 0 (1-2*p) +
      (∫ q in (Ioi p ∪ S) ∩ Ioo (0:ℝ) (1-p), compensation p q) +
      4*charge (1-p) (recover p S) ≤ p*leading 1 gain p := by
  have hp0 : p ∈ Ioo (0:ℝ) 1 := ⟨by linarith [hp.1],hp.2⟩
  have hr := sub_pos.mpr hp.2
  have above (q : ℝ) (hq : q ∈ Ioi p ∪ S) : (1-p)/2 < q := by
    rcases hq with a|a
    · have t : p < q := a
      linarith [hp.1]
    exact sep a
  have hA := measurableSet_Ioi (a:=p) |>.union hS
  have l := (largest hr (restore_safe p) hA (half_pos hr) (fun q h => (above q h).le)).1
  have m : 4 * charge (1-p) (restrictMax (Ioi p ∪ S) (restore p)) =
      ∫ q in (Ioi p ∪ S) ∩ Ioo (0:ℝ) (1-p), compensation p q := by
    rw [l,← integral_const_mul]
    apply setIntegral_congr_fun (hA.inter measurableSet_Ioo)
    exact fun q h => second_restore hp0 ⟨above q h.1,h.2.2⟩
  rw [← m,leading,mul_div_cancel₀ _ hp0.1.ne']
  linarith only [budget_at hr hS inc,first_restore hp0]

#print axioms initial_gain
#print axioms switched
end Peaks
