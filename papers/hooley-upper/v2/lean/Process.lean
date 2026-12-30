import HooleyDistribution
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap

/-! The actual continuous density and the largest piece in physical units.
The state contains no tie-breaking order. Inserting a part commutes with
inserting any other part. -/
noncomputable section
open MeasureTheory Set Filter Topology DeltaLimit StickFour
open scoped unitInterval
namespace Peaks

abbrev Curve := C(ℝ,ℝ)
abbrev State := ℝ × Curve

def shift (p : ℝ) (g : Curve) : Curve := ⟨fun x => (g x + g (x-p))/2, by fun_prop⟩
def put (p : ℝ) (z : State) : State := (max p z.1,shift p z.2)
def stretch (s : ℝ) (g : Curve) : Curve := ⟨fun x => g (x/s)/s, by fun_prop⟩
def biggest (ω : Path) := ⨆ n, piece ω n
private lemma at_path (F : Path → ℝ → ℂ) (h : Measurable (fun z : Path × ℝ => F z.1 z.2))
    (ω : Path) : Measurable (F ω) :=
  h.comp (show Measurable (fun u : ℝ => (ω,u)) from measurable_const.prodMk measurable_id)

lemma spectrum_section (ω : Path) : Measurable (bits (piece ω)) :=
  at_path (fun w => bits (piece w)) spectrum_measurable ω

def form (ω : Path) : Curve := ⟨Hooley.densityAt ω,
  invCont (spectrum_section ω)⟩
def state (s : ℝ) (ω : Path) : State := (s*biggest ω,stretch s (form ω))

lemma shift_eval (p : ℝ) (g : Curve) (x : ℝ) :
    shift p g x = (g x + g (x-p))/2 := rfl
lemma state_eval (s : ℝ) (ω : Path) (x : ℝ) :
    (state s ω).2 x = Hooley.densityAt ω (x/s)/s := rfl

lemma put_comm (p q : ℝ) (z : State) : put p (put q z) = put q (put p z) := by
  refine Prod.ext (max_left_comm p q z.1) ?_
  ext x
  change shift p (shift q z.2) x = shift q (shift p z.2) x
  simp only [shift_eval,show x-p-q=x-q-p by ring]
  ring

@[fun_prop] lemma shift_meas : Measurable (fun t : ℝ × Curve => shift t.1 t.2) := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro x
  simp only [shift_eval]
  fun_prop

@[fun_prop] lemma put_meas : Measurable (fun t : ℝ × State => put t.1 t.2) := by
  exact (measurable_fst.max (measurable_fst.comp measurable_snd)).prodMk
    (shift_meas.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))

@[fun_prop] lemma shift_m {X : Type*} [MeasurableSpace X] {p : X → ℝ} {z : X → Curve}
    (hp : Measurable p) (hz : Measurable z) : Measurable fun t => shift (p t) (z t) :=
  shift_meas.comp (hp.prodMk hz)

@[fun_prop] lemma put_m {X : Type*} [MeasurableSpace X] {p : X → ℝ} {z : X → State}
    (hp : Measurable p) (hz : Measurable z) : Measurable fun t => put (p t) (z t) :=
  put_meas.comp (hp.prodMk hz)

@[fun_prop] lemma form_meas : Measurable form := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro x
  have hm : Continuous (phase x) := by unfold phase wave; fun_prop
  exact Complex.measurable_re.comp (StronglyMeasurable.integral_prod_right
    (f:=fun ω u => phase x u * bits (piece ω) u)
    ((hm.measurable.comp measurable_snd).mul spectrum_measurable).stronglyMeasurable).measurable

@[fun_prop] lemma biggest_m : Measurable biggest :=
  Measurable.iSup (fun n => (piece_cont n).measurable)

@[fun_prop] lemma stretch_m {X : Type*} [MeasurableSpace X] {s : X → ℝ} {z : X → Curve}
    (hs : Measurable s) (hz : Measurable z) : Measurable fun t => stretch (s t) (z t) := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro x
  change Measurable (fun t => z t (x/s t)/s t)
  exact ((continuous_eval (F:=Curve)).measurable.comp
    (hz.prodMk (measurable_const.div hs))).div hs

@[fun_prop] lemma state_m {X : Type*} [MeasurableSpace X] {s : X → ℝ} {ω : X → Path}
    (hs : Measurable s) (hw : Measurable ω) : Measurable fun t => state (s t) (ω t) :=
  (hs.mul (biggest_m.comp hw)).prodMk (stretch_m hs (form_meas.comp hw))

@[fun_prop] lemma state_m' (s : ℝ) : Measurable (state s) :=
  state_m measurable_const measurable_id

lemma big_piece (ω : Path) (n : ℕ) : piece ω n ≤ biggest ω :=
  le_ciSup (show BddAbove (range (piece ω)) from
    ⟨1,by rintro _ ⟨i,rfl⟩; exact (piece_unit ω i).2⟩) n

lemma biggest_unit (ω : Path) : biggest ω ∈ Icc (0:ℝ) 1 :=
  ⟨le_trans (piece_unit ω 0).1 (big_piece ω 0),ciSup_le fun n => (piece_unit ω n).2⟩

lemma state_range {s : ℝ} (h : 0 < s) (ω : Path) : (state s ω).1 ∈ Icc (0:ℝ) s :=
  ⟨mul_nonneg h.le (biggest_unit ω).1, mul_le_of_le_one_right h.le (biggest_unit ω).2⟩

lemma biggest_split (ω : Path) (h : (ω 0:ℝ) < 1) :
    biggest ω = max (ω 0:ℝ) ((1-(ω 0:ℝ))*biggest (rest ω)) := by
  have u := sub_pos.mpr h
  apply le_antisymm
  · apply ciSup_le
    rintro (_|i)
    · rw [piece_zero]; exact le_max_left _ _
    rw [piece_succ]
    exact le_max_of_le_right (mul_le_mul_of_nonneg_left (big_piece _ _) u.le)
  apply max_le
  · simpa only [piece_zero] using big_piece ω 0
  rw [mul_comm,← le_div_iff₀ u]
  apply ciSup_le
  intro n
  rw [le_div_iff₀ u,mul_comm,← piece_succ]
  exact big_piece _ _

theorem spectral_split (ω : Path) (u : ℝ) :
    bits (piece ω) u =
    bit u (ω 0) * bits (piece (rest ω)) ((1-(ω 0:ℝ))*u) := by
  have h := (DivisorProfile.summable_bits (piece_summable ω) u).comp
    (tendsto_add_atTop_nat 1)
  have k := (DivisorProfile.summable_bits (piece_summable (rest ω)) ((1-(ω 0:ℝ))*u)).const_mul
    (bit u (ω 0))
  refine tendsto_nhds_unique h ?_
  refine k.congr (fun n => ?_)
  dsimp only [Function.comp_apply]
  rw [Finset.prod_range_succ',piece_zero]
  have e (i : ℕ) :
      bit u (piece ω (i+1)) = bit ((1-(ω 0:ℝ))*u) (piece (rest ω) i) := by
    rw [piece_succ]
    unfold bit phase
    rw [show 2*Real.pi*u*(-((1-(ω 0:ℝ))*piece (rest ω) i)) =
        2*Real.pi*((1-(ω 0:ℝ))*u)*(-piece (rest ω) i) by ring]
  simp only [e,mul_comm]

lemma density_split (ω : Path) (ho : (ω 0:ℝ) < 1)
    (ht : Integrable (fun u => ‖bits (piece (rest ω)) u‖)) (x : ℝ) :
    form ω x = (form (rest ω) (x/(1-(ω 0:ℝ))) +
      form (rest ω) ((x-(ω 0:ℝ))/(1-(ω 0:ℝ))))/(2*(1-(ω 0:ℝ))) := by
  let a := (ω 0:ℝ)
  let r := 1-a
  let g := bits (piece (rest ω))
  have hr : 0 < r := sub_pos.mpr ho
  let F (y u : ℝ) := phase (y/r) u * g u
  have hM : Measurable g := spectrum_section (rest ω)
  have hi (y : ℝ) : Integrable (fun u => F y (r*u)) :=
    (phaseInt hM ht (y/r)).comp_mul_left' hr.ne'
  have scale (y u : ℝ) : phase (y/r) (r*u) = phase y u := by
    unfold phase
    congr 1
    field_simp
  have e (u : ℝ) : phase x u * bits (piece ω) u =
      (F x (r*u) + F (x-a) (r*u))/2 := by
    have a₀ : phase x u * phase (-a) u = phase (x-a) u := by
      unfold phase wave
      rw [← Complex.exp_add]
      push_cast
      congr 1
      ring
    rw [spectral_split]
    change phase x u * (bit u a * g (r*u)) = _
    simp only [F,scale,bit]
    linear_combination (g (r*u)/2) * a₀
  change (∫ u, phase x u * bits (piece ω) u).re =
    ((∫ u, F x u).re + (∫ u, F (x-a) u).re)/(2*r)
  simp_rw [e]
  rw [integral_div,integral_add (hi x) (hi (x-a)),
    Measure.integral_comp_mul_left (F x) r,Measure.integral_comp_mul_left (F (x-a)) r,
    abs_of_pos (inv_pos.mpr hr)]
  have sm (a : ℝ) (z : ℂ) : (a • z).re = a*z.re := by rw [Complex.smul_re,smul_eq_mul]
  simp only [Complex.div_ofNat_re, Complex.add_re,sm]
  ring

end Peaks
