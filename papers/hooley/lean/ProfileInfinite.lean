import ProfileSupport

/-! Summable sequences can leave some mass unallocated. This permits
measurable definitions even on the null set of incomplete partitions. -/
noncomputable section
open Finset Filter Topology MeasureTheory DeltaLimit
namespace DivisorProfile

theorem summable_bits {p : ℕ → ℝ} (hp : Summable p) (u : ℝ) :
    Tendsto (fun m => ∏ i ∈ range m, bit u (p i)) atTop (𝓝 (bits p u)) := by
  apply Multipliable.tendsto_prod_tprod_nat
  have h : Summable (fun i => ‖bit u (p i) - 1‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun i => bit_cost u (p i))
      (hp.abs.mul_left |2*Real.pi*u|)
  simpa only [add_sub_cancel] using multipliable_one_add_of_summable
    (f:=fun i => bit u (p i) - 1) h

variable {Ω : Type*} [MeasurableSpace Ω] {p : Ω → ℕ → ℝ}

private lemma compose_bit {f : ℝ → ℝ → ℂ}
    (h : Continuous (fun a : ℝ × ℝ => f a.1 a.2)) {g : Ω → ℝ} (hg : Measurable g) :
    Measurable (fun z : Ω × ℝ => f z.2 (g z.1)) :=
  h.measurable.comp (measurable_snd.prodMk (hg.comp measurable_fst))

set_option maxHeartbeats 1000000 in
lemma measurable_spectrum (hp : ∀ ω, Summable (p ω))
    (mp : ∀ i, Measurable (fun ω => p ω i)) :
    Measurable (fun z : Ω × ℝ => bits (p z.1) z.2) := by
  let F (m : ℕ) (z : Ω × ℝ) := ∏ i ∈ range m, bit z.2 (p z.1 i)
  have h : Continuous (fun a : ℝ × ℝ => bit a.1 a.2) := by
    unfold bit phase wave
    fun_prop
  have step (i : ℕ) : Measurable (fun z : Ω × ℝ => bit z.2 (p z.1 i)) :=
    compose_bit (Ω:=Ω) (f:=bit) (g:=fun ω => p ω i) h (mp i)
  have hm (m : ℕ) : Measurable (F m) := by
    unfold F
    exact Finset.measurable_prod _ fun i _ => step i
  exact measurable_of_tendsto_metrizable hm (tendsto_pi_nhds.mpr
    fun z => summable_bits (hp z.1) z.2)

lemma measurable_maximum (my : Measurable (fun z : Ω × ℝ => bits (p z.1) z.2)) :
    Measurable (fun ω => height (p ω)) := by
  apply measurable_const.max
  apply Measurable.iSup
  intro q
  have hm : Continuous (phase q) := by unfold phase wave; fun_prop
  exact Complex.measurable_re.comp (StronglyMeasurable.integral_prod_right
    (f:=fun ω u => phase q u * bits (p ω) u)
    ((hm.measurable.comp measurable_snd).mul my).stronglyMeasurable).measurable

#print axioms summable_bits
#print axioms measurable_spectrum
end DivisorProfile
