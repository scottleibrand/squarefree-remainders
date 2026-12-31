import AiryAdjoint
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! Single reference-measure calculation for both unit-spaced samples and Lebesgue integration. -/
noncomputable section
open MeasureTheory Set Real
open scoped Function
namespace AiryODE

def times (n : ℕ) : Set ℝ := Ico (n:ℝ) (n+1)
def Grid (ρ : Measure ℝ) := ∀ n : ℕ, ρ.real (times n) = 1

theorem grid_volume : Grid volume := by
  intro n
  simp [times, Real.volume_real_Ico]

theorem times_union : (⋃ n, times n) = Ici 0 := by
  ext x
  simp only [times,mem_iUnion,mem_Ico,mem_Ici]
  exact ⟨fun ⟨n,hn,_⟩ => (Nat.cast_nonneg n).trans hn,
    fun hx => ⟨⌊x⌋₊,Nat.floor_le hx,Nat.lt_floor_add_one x⟩⟩

theorem times_disjoint : Pairwise (Disjoint on times) := by
  intro n m h
  apply Set.disjoint_left.mpr
  intro x hn hm
  rw [times,mem_Ico] at hn hm
  rcases lt_or_gt_of_ne h with h|h
  · exact (not_lt.mpr (show (n:ℝ)+1 ≤ m by exact_mod_cast h)) (hm.1.trans_lt hn.2)
  · exact (not_lt.mpr (show (m:ℝ)+1 ≤ n by exact_mod_cast h)) (hn.1.trans_lt hm.2)

def cut (f : ℝ → ℝ) := (Ici (0:ℝ)).indicator f

@[simp] theorem cut_right {x : ℝ} (h : 0 ≤ x) (f : ℝ → ℝ) : cut f x = f x :=
  indicator_of_mem (show x ∈ Ici 0 from h) _
@[simp] theorem cut_left {x : ℝ} (h : x < 0) (f : ℝ → ℝ) : cut f x = 0 :=
  indicator_of_notMem (show x ∉ Ici 0 by simpa using h) _

def env (h l : ℝ) := cut (envelopeFn h l)
def test (h r : ℝ) := cut (shape h r)
def weightFn (h l x : ℝ) := weight l (h*x)

theorem env_pos (h l x : ℝ) : 0 ≤ env h l x := by
  rcases le_or_gt 0 x with hx|hx
  · rw [env,cut_right hx]; exact env_nn _ _ _
  · simp [env,hx]

theorem test_pos {h r : ℝ} (hh : 0 ≤ h) (hr : 0 ≤ r) (x : ℝ) : 0 ≤ test h r x := by
  rcases le_or_gt 0 x with hx|hx
  · rw [test,cut_right hx]; exact shape_nn hh hr hx
  · simp [test,hx]

@[fun_prop] theorem env_meas (h l : ℝ) : Measurable (env h l) :=
  (cEnv h l).measurable.indicator measurableSet_Ici
@[fun_prop] theorem test_meas (h r : ℝ) : Measurable (test h r) :=
  (cShape h r).measurable.indicator measurableSet_Ici

variable {ρ : Measure ℝ}

theorem grid_geom (g : Grid ρ) {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun x : ℝ => exp (-c*x)) (Ici 0) ρ ∧
    (∫ x in Ici (0:ℝ), exp (-c*x) ∂ρ) ≤ (1-exp (-c))⁻¹ := by
  let f := fun x => exp (-c*x)
  have fn (x : ℝ) : 0 ≤ f x := (exp_pos _).le
  have geo := summable_geometric_of_lt_one (exp_pos (-c)).le
    (exp_lt_one_iff.mpr (neg_lt_zero.mpr hc))
  have fin (n : ℕ) : ρ (times n) ≠ ⊤ := by
    intro e; have h := g n; simp [measureReal_def,e] at h
  have b (n : ℕ) (x : ℝ) (hx : x ∈ times n) : f x ≤ exp (-c)^n := by
    unfold f; rw [← exp_nat_mul, exp_le_exp]
    exact (mul_le_mul_of_nonpos_left hx.1 (neg_nonpos.mpr hc.le)).trans (mul_comm _ _).le
  have i (n : ℕ) : IntegrableOn f (times n) ρ := by
    refine (integrableOn_const (C := exp (-c)^n) (fin n)).mono'
      (show Continuous f by unfold f; fun_prop).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (s := times n) measurableSet_Ico] with x hx
    rw [Real.norm_eq_abs,abs_of_nonneg (fn x)]
    exact b n x hx
  have e (n : ℕ) : ‖∫ x in times n, f x ∂ρ‖ ≤ exp (-c)^n := by
    rw [Real.norm_eq_abs,abs_of_nonneg (integral_nonneg fn)]
    have u := setIntegral_mono_on (i n) (integrableOn_const (fin n)) measurableSet_Ico (b n)
    rw [setIntegral_const, g n,one_smul] at u
    exact u
  have su := Summable.of_norm_bounded geo e
  have j := integrableOn_iUnion_of_summable_integral_norm i (by
    simp_rw [Real.norm_eq_abs,abs_of_nonneg (fn _)]
    exact su)
  rw [← times_union]
  refine ⟨j,?_⟩
  rw [integral_iUnion (s := times) (fun _ => measurableSet_Ico) times_disjoint j,
    ← tsum_geometric_of_lt_one (exp_pos (-c)).le (exp_lt_one_iff.mpr (neg_lt_zero.mpr hc))]
  exact su.tsum_le_tsum (fun n => (le_abs_self _).trans (e n)) geo

#print axioms grid_volume
#print axioms grid_geom

def lattice : Measure ℝ := Measure.map (fun n : ℤ => (n:ℝ)) Measure.count

theorem grid_lattice : Grid lattice := by
  intro n
  have pre : (fun z : ℤ => (z:ℝ)) ⁻¹' times n = {(n:ℤ)} := by
    ext z
    simp only [mem_preimage,times,mem_Ico,mem_singleton_iff]
    constructor
    · intro h
      have a : (n:ℤ) ≤ z := by exact_mod_cast h.1
      have b : z < (n:ℤ) + 1 := by exact_mod_cast h.2
      omega
    · rintro rfl
      simp
  rw [measureReal_def,lattice,Measure.map_apply (by fun_prop)
    (show MeasurableSet (times n) from measurableSet_Ico),pre,Measure.count_singleton,
    ENNReal.toReal_one]

theorem geom_price {l h : ℝ} (hl : 0 < l) (hh : 0 < h) (hu : h ≤ 1) :
    h * (1-exp (-(2*l*h)))⁻¹ ≤ 1 + (2*l)⁻¹ := by
  let c := 2*l*h
  have hc : 0 < c := by unfold c; positivity
  have e : (1+c)*exp (-c) ≤ 1 := by
    rw [exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _),one_mul,add_comm]
    exact add_one_le_exp c
  have hp : 0 < 1-exp (-c) := sub_pos.mpr (exp_lt_one_iff.mpr (by linarith))
  rw [← div_eq_mul_inv]
  refine le_trans ?_ (add_le_add_left hu ((2*l)⁻¹))
  apply (div_le_iff₀ hp).mpr
  apply le_of_mul_le_mul_left _ (show 0 < 2*l by positivity)
  rw [← mul_assoc,mul_add,mul_inv_cancel₀ (by positivity)]
  change c ≤ (c+1)*(1-exp (-c))
  linarith only [e]

theorem env_sq (g : Grid ρ) {h l : ℝ} (hl : 0 < l) (hh : 0 < h) (hu : h ≤ 1) :
    Integrable (fun x => env h l x ^ 2) ρ ∧
    (∫ x, env h l x ^ 2 ∂ρ) ≤ 1 + (2*l)⁻¹ := by
  have eq : (fun x => env h l x^2) =
      (Ici (0:ℝ)).indicator (fun x => h * exp (-(2*l*h)*x)) := by
    funext x
    rcases le_or_gt 0 x with hx|hx
    · rw [env,cut_right hx,indicator_of_mem (show x ∈ Ici 0 from hx),envelopeFn,
        mul_pow,Real.sq_sqrt hh.le,sq,← exp_add]
      congr 2;ring
    · rw [env,cut_left hx,indicator_of_notMem (show x ∉ Ici 0 by simpa using hx)]
      simp
  rw [eq]
  have a := grid_geom g (mul_pos (mul_pos (by norm_num : (0:ℝ) < 2) hl) hh)
  refine ⟨(integrable_indicator_iff measurableSet_Ici).mpr (a.1.const_mul _),?_⟩
  rw [integral_indicator measurableSet_Ici,integral_const_mul]
  exact (mul_le_mul_of_nonneg_left a.2 hh.le).trans (geom_price hl hh hu)

theorem env_mem (g : Grid ρ) {h l : ℝ} (hl : 0 < l) (hh : 0 < h) (hu : h ≤ 1) :
    MemLp (env h l) 2 ρ :=
  (memLp_two_iff_integrable_sq (env_meas h l).aestronglyMeasurable).mpr (env_sq g hl hh hu).1

#print axioms grid_lattice
#print axioms env_sq
end AiryODE
