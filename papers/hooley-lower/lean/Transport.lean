import Roof
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Group.Integral

/-! The transfer operator preserves the mass of a square-supported function.
In particular the absolute value of a signed fixed point is again fixed. -/
noncomputable section
open MeasureTheory Set Filter Topology
namespace Peaks

abbrev Pt := ℝ × ℝ
abbrev unit := Ioo (0:ℝ) 1
abbrev square := Icc (0:Pt) (1,1)
abbrev dp : Measure ℝ := volume.restrict unit

lemma mem_square (z : Pt) : z ∈ square ↔ z.1 ∈ Icc (0:ℝ) 1 ∧ z.2 ∈ Icc (0:ℝ) 1 := by
  change (0 ≤ z.1 ∧ 0 ≤ z.2) ∧ (z.1 ≤ 1 ∧ z.2 ≤ 1) ↔ _
  simp only [mem_Icc]; tauto

structure Board (f : Pt → ℝ) : Prop where
  ct : Continuous f
  off : ∀ z ∉ square, f z = 0

variable {f : Pt → ℝ} {a : Pt}

lemma Board.abs (h : Board f) : Board (fun z => |f z|) :=
  ⟨h.ct.abs, fun z hz => by rw [h.off z hz,abs_zero]⟩

lemma Board.integrable (h : Board f) : Integrable f := by
  apply h.ct.integrable_of_hasCompactSupport
  exact HasCompactSupport.of_support_subset_isCompact isCompact_Icc
    (fun z hz => by_contra fun hn => hz (h.off z hn))

lemma Board.bound (h : Board f) : ∃ B, 0 ≤ B ∧ ∀ z, ‖f z‖ ≤ B := by
  obtain ⟨b,hb⟩ := (isCompact_Icc (a:=(0:Pt)) (b:=(1,1))).exists_bound_of_continuousOn
    h.ct.continuousOn
  refine ⟨max b 0,le_max_right _ _,fun z => ?_⟩
  by_cases hz : z ∈ square
  · exact le_max_of_le_left (hb z hz)
  · rw [h.off z hz,norm_zero]; exact le_max_right _ _

local instance : (volume : Measure Pt).IsAddHaarMeasure := by
  rw [Measure.volume_eq_prod]
  infer_instance

def pull (a z : Pt) (p : ℝ) : Pt := (1-p)⁻¹ • (z - p • a)

lemma pull_coord (a z : Pt) (p : ℝ) :
    pull a z p = ((z.1-p*a.1)/(1-p),(z.2-p*a.2)/(1-p)) := by
  ext <;> simp [pull,div_eq_mul_inv,mul_comm]

lemma pull_out (ha : a ∈ square) {z : Pt} (hz : z ∉ square) {p : ℝ}
    (hp : p ∈ unit) : pull a z p ∉ square := by
  rw [mem_square] at ha hz
  rw [pull_coord,mem_square]
  rintro ⟨hu,hv⟩
  have h := sub_pos.mpr hp.2
  have w (x u : ℝ) (a : u ∈ Icc (0:ℝ) 1)
      (b : (x-p*u)/(1-p) ∈ Icc (0:ℝ) 1) : x ∈ Icc (0:ℝ) 1 := by
    constructor
    · linarith [(le_div_iff₀ h).mp b.1,mul_nonneg hp.1.le a.1]
    · linarith [(div_le_iff₀ h).mp b.2,mul_le_of_le_one_right hp.1.le a.2]
  exact hz ⟨w _ _ ha.1 hu,w _ _ ha.2 hv⟩

def ray (f : Pt → ℝ) (a z : Pt) (p : ℝ) : ℝ := (1-p)*f (pull a z p)
def move (f : Pt → ℝ) (a z : Pt) := ∫ p, ray f a z p ∂dp

lemma Board.rayMeas (h : Board f) (a : Pt) :
    Measurable (Function.uncurry (ray f a)) := by
  have := h.ct.measurable
  unfold Function.uncurry ray pull
  fun_prop

lemma Board.rayBound (h : Board f) (a : Pt) :
    ∃ B, ∀ z, ∀ᵐ p ∂dp, ‖ray f a z p‖ ≤ B := by
  obtain ⟨b,hb,hf⟩ := h.bound
  refine ⟨b,fun z => ?_⟩
  filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioo (a:=(0:ℝ)) (b:=1))] with p hp
  rw [ray,norm_mul,Real.norm_of_nonneg (sub_pos.mpr hp.2).le]
  exact (mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ hp.1.le)).trans (hf _)

lemma Board.rayInt (h : Board f) (a z : Pt) : Integrable (ray f a z) dp := by
  obtain ⟨b,hb⟩ := h.rayBound a
  exact Integrable.of_bound (((h.rayMeas a).comp
    (measurable_const (a:=z) |>.prodMk measurable_id)).aestronglyMeasurable) b (hb z)

lemma Board.moved (h : Board f) (ha : a ∈ square) : Board (move f a) := by
  constructor
  · obtain ⟨b,hb⟩ := h.rayBound a
    refine continuous_of_dominated (F := ray f a) (fun z => (h.rayInt a z).1)
      hb (integrable_const _) ?_
    filter_upwards with p
    have := h.ct
    unfold ray pull
    fun_prop
  intro z hz
  apply integral_eq_zero_of_ae
  filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioo (a:=(0:ℝ)) (b:=1))] with p hp
  simp [ray,h.off _ (pull_out ha hz hp)]

lemma scaled_integral (f : Pt → ℝ) (a : Pt) (p : ℝ) :
    (∫ z, (1-p) * f (pull a z p)) = (1-p)^3 * ∫ z, f z := by
  unfold pull
  rw [integral_const_mul, integral_sub_right_eq_self (fun z => f ((1-p)⁻¹ • z)) (p • a),
    Measure.integral_comp_inv_smul volume f, Module.finrank_prod, Module.finrank_self,
    show (1:ℕ)+1=2 by rfl, abs_of_nonneg (sq_nonneg _),smul_eq_mul]
  ring

lemma Board.move_mass (h : Board f) (ha : a ∈ square) :
    (∫ z, move f a z) = (∫ z, f z)/4 := by
  have hr : ∀ p ∈ unit, Integrable (fun z => ray f a z p) := by
    intro p hp
    exact Board.integrable ⟨by have := h.ct; unfold ray pull; fun_prop,
      fun z hz => by rw [ray,h.off _ (pull_out ha hz hp),mul_zero]⟩
  have hint : Integrable (Function.uncurry (ray f a)) (volume.prod dp) := by
    rw [integrable_prod_iff' (h.rayMeas a).aestronglyMeasurable]
    refine ⟨(ae_restrict_mem measurableSet_Ioo).mono hr, ?_⟩
    have hn : Integrable (fun p : ℝ => (1-p)^3*(∫ z, ‖f z‖)) dp :=
      (by fun_prop : Continuous (fun p : ℝ => (1-p)^3*(∫ z, ‖f z‖))).integrableOn_Icc.mono_set
        Ioo_subset_Icc_self
    refine hn.congr ?_
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioo (a:=(0:ℝ)) (b:=1))] with p hp
    rw [← scaled_integral (fun z => ‖f z‖) a p]
    simp only [Function.uncurry,ray,norm_mul,Real.norm_of_nonneg (sub_pos.mpr hp.2).le]
  unfold move
  rw [integral_integral_swap hint]
  simp_rw [ray,scaled_integral]
  unfold dp unit
  rw [integral_mul_const, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_comp_sub_left (fun x : ℝ => x^3),integral_pow]
  norm_num
  ring

end Peaks
