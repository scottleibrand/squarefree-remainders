import Control

/-! Remove the bounded-test restriction for the quadratic scores. -/
noncomputable section
open MeasureTheory Set Filter Topology StickFour
namespace Peaks
variable {s : ℝ} {F : State → ℝ}

def trim (n : ℕ) (F : State → ℝ) : State → ℝ :=
  {z | ‖F z‖ ≤ (n:ℝ)+1}.indicator F

lemma Safe.trimS (h : Safe F) (n : ℕ) : Safe (trim n F) :=
  h.mask (measurableSet_le h.meas.norm measurable_const)

lemma trim_limit (F : State → ℝ) (z : State) :
    ∀ᶠ n : ℕ in atTop, trim n F z = F z := by
  filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
    (eventually_ge_atTop ‖F z‖)] with n hn
  apply indicator_of_mem
  exact hn.trans (le_add_of_nonneg_right zero_le_one)

lemma charge_scale {c : ℝ} (F : State → ℝ) (s : ℝ) :
    charge s (fun z => F z / c) = charge s F / c := by
  rw [charge,charge,integral_div]; ring

lemma test_bounded (hs : 0 < s) (h : Measurable F) {c : ℝ} (hc : 0 < c)
    (hb : ∀ z, ‖F z‖ ≤ c) : weighted s F = exposed s F := by
  have t : Test (fun z => F z/c) := by
    refine ⟨h.div_const _,fun z => ?_⟩
    rw [norm_div,Real.norm_of_nonneg hc.le,div_le_one hc]
    exact hb z
  have d (p : ℝ) : before p (fun z => F z/c) = fun z => before p F z / c := by
    funext z; unfold before; split <;> simp
  have e : size (fun z => F z/c) = fun z => size F z / c := by
    funext z; unfold size; ring
  have r := size_bias t hs
  simp only [weighted,exposed,e,d,charge_scale,integral_div,mul_div_assoc'] at r
  unfold weighted exposed
  exact (div_left_inj' hc.ne').mp r

lemma trim_identity (hs : 0 < s) (h : Safe F) (n : ℕ) :
    weighted s (trim n F) = exposed s (trim n F) := by
  have c : 0 < (n:ℝ)+1 := by positivity
  apply test_bounded hs (h.trimS n).meas c
  intro z
  by_cases b : ‖F z‖ ≤ (n:ℝ)+1
  · simpa only [trim,indicator_of_mem (show z ∈ {z | ‖F z‖ ≤ (n:ℝ)+1} from b)] using b
  rw [trim,indicator_of_notMem (show z ∉ {z | ‖F z‖ ≤ (n:ℝ)+1} from b),norm_zero]
  exact c.le

lemma weighted_limit (hs : 0 < s) (h : Safe F) :
    Tendsto (fun n => weighted s (trim n F)) atTop (𝓝 (weighted s F)) := by
  unfold weighted charge
  apply Tendsto.const_mul
  refine tendsto_integral_of_dominated_convergence
    (fun ω => s*(Hooley.maximum ω^2/s^2))
    (fun n => ((size_m (h.trimS n).meas).comp (state_m' s)).aestronglyMeasurable)
    ((Hooley.distribution.1.div_const _).const_mul _) ?_ ?_
  · intro n
    filter_upwards [(h.trimS n).bound hs] with ω hw
    rw [size,norm_mul,Real.norm_of_nonneg (state_range hs ω).1]
    exact mul_le_mul (state_range hs _).2 hw (norm_nonneg _) hs.le
  filter_upwards with ω
  apply tendsto_const_nhds.congr'
  filter_upwards [trim_limit F (state s ω)] with n he
  simp only [size,he]

lemma lead_limit (hs : 0 < s) (p : ℝ) (h : Safe F) :
    Tendsto (fun n => charge s (before p (trim n F))) atTop
      (𝓝 (charge s (before p F))) := by
  unfold charge
  apply Tendsto.const_mul
  refine tendsto_integral_of_dominated_convergence _ (fun n =>
    (((h.trimS n).beforeS p).integrable hs).1) (Hooley.distribution.1.div_const _)
    (fun n => ((h.trimS n).beforeS p).bound hs) ?_
  filter_upwards with ω
  apply tendsto_const_nhds.congr'
  filter_upwards [trim_limit F (put p (state s ω))] with n he
  simp only [before,he]

lemma exposed_limit (_hs : 0 < s) (h : Safe F) :
    Tendsto (fun n => exposed s (trim n F)) atTop (𝓝 (exposed s F)) := by
  unfold exposed
  apply Tendsto.const_mul
  have d : IntegrableOn (fun p : ℝ => (s-p)*moment) (Ioo (0:ℝ) s) :=
    (by fun_prop : Continuous (fun p : ℝ => (s-p)*moment)).integrableOn_Icc.mono_set
      Ioo_subset_Icc_self
  refine tendsto_integral_of_dominated_convergence _ (fun n =>
    (charge_m (F:=fun p => before p (trim n F)) (measurable_const.sub measurable_id)
      (before_m measurable_fst (h.trimS n).meas measurable_snd)).aestronglyMeasurable)
    d ?_ ?_
  · intro n
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with p hp
    exact ((h.trimS n).beforeS p).charge (sub_pos.mpr hp.2)
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with p hp
  exact lead_limit (sub_pos.mpr hp.2) p h

theorem quadratic_bias (h : Safe F) (hs : 0 < s) : weighted s F = exposed s F :=
  tendsto_nhds_unique ((weighted_limit hs h).congr fun n => trim_identity hs h n)
    (exposed_limit hs h)

#print axioms quadratic_bias
end Peaks
