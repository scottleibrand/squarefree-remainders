import AiryKernel

/-! Remove normalization exactly. The remaining exponent is the sum of the
ordinary Airy energies, and the endpoint quantity is a scalar integral. -/
noncomputable section
open Real Set MeasureTheory
open scoped RealInnerProductSpace
namespace AiryODE

def root3 (x : ℝ) := x ^ ((↑(3:ℕ):ℝ)⁻¹)
def dilation (a d : ℝ) := root3 (2*d/a)
def energy (a d : ℝ) := (-z) * root3 (a*d^2/2)

theorem root3_pow {x : ℝ} (hx : 0 ≤ x) : (root3 x)^3 = x :=
  rpow_inv_natCast_pow hx (by decide)

theorem root3_cube {x : ℝ} (hx : 0 ≤ x) : root3 (x^3) = x :=
  pow_rpow_inv_natCast hx (by decide)

theorem dilation_pos {a d : ℝ} (ha : 0 < a) (hd : 0 < d) : 0 < dilation a d :=
  Real.rpow_pos_of_pos (by positivity) _

theorem charge_of_dilation {a d : ℝ} (ha : 0 < a) (hd : 0 < d) :
    a*(dilation a d)^3/2 = d := by
  rw [dilation,root3_pow (by positivity)]
  field_simp

variable {ρ : Measure ℝ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {l b A M h : ℝ}

namespace Step
variable (j : Step ρ μ l b A M)

def d := j.a*j.r^3/2

theorem d_pos : 0 < j.d := by
  unfold d;have := j.law.pos;have := j.pos;positivity

theorem r_eq : dilation j.a j.d = j.r := by
  have p := j.law.pos
  rw [dilation,d,show 2*(j.a*j.r^3/2)/j.a = j.r^3 by field_simp,root3_cube j.pos.le]

theorem energy_eq (h : ℝ) : j.k h/2 = h^2 * energy j.a j.d := by
  have hp := j.law.pos
  rw [energy,d,show j.a*(j.a*j.r^3/2)^2/2 = (j.a*j.r^2/2)^3 by ring,
    root3_cube (by positivity)]
  unfold Step.k cost;ring

theorem charge_eq (h : ℝ) : j.charge h = j.d * h^3 := by unfold d charge;ring

#print axioms energy_eq
#print axioms r_eq
end Step

variable [IsProbabilityMeasure μ] [ρ.InnerRegularCompactLTTop] [IsLocallyFiniteMeasure ρ]

def rawProduct (j : ℕ → Step ρ μ l b A M) (hh : 0 < h) : ℕ → Space ρ →L[ℝ] Space ρ
  | 0 => ContinuousLinearMap.id ℝ _
  | n+1 => ((j n).raw hh).comp (rawProduct j hh n)

def energySum (j : ℕ → Step ρ μ l b A M) (n : ℕ) :=
  ∑ i ∈ Finset.range n, energy (j i).a (j i).d

theorem product_eq (j : ℕ → Step ρ μ l b A M) (hh : 0 < h) (n : ℕ) :
    product j hh n = exp (h^2*energySum j n) • rawProduct j hh n := by
  induction n with
  | zero => simp [product,energySum,rawProduct]
  | succ n ih =>
    apply ContinuousLinearMap.ext
    intro v
    rw [product,rawProduct,ContinuousLinearMap.comp_apply,ih,smul_apply,
      smul_apply,ContinuousLinearMap.comp_apply,Step.op,
      smul_apply,map_smul,smul_smul,← exp_add,Step.energy_eq]
    rw [energySum,energySum,Finset.sum_range_succ,mul_add,add_comm]

theorem norm_eq (j : ℕ → Step ρ μ l b A M) (hh : 0 < h) (n : ℕ) :
    ‖product j hh n‖ = exp (h^2*energySum j n)*‖rawProduct j hh n‖ := by
  rw [product_eq,norm_smul,Real.norm_eq_abs,abs_of_pos (exp_pos _)]

def scalar (j : ℕ → Step ρ μ l b A M) (h : ℝ) (f : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0 => f
  | n+1 => kernel μ (j n).Z ((j n).d*h^3) (scalar j h f n)

omit [ρ.InnerRegularCompactLTTop] [IsLocallyFiniteMeasure ρ] in
theorem kernel_meas
    {Z : Ω → ℝ} (z : Measurable Z) (d : ℝ) {f : ℝ → ℝ} (mf : Measurable f) :
    Measurable (kernel μ Z d f) := by
  let F := fun x t => arrival d f (x+Z t)
  have a : Measurable (Function.uncurry F) :=
    (arrival_meas _ mf).comp (measurable_fst.add (z.comp measurable_snd))
  exact (a.stronglyMeasurable.integral_prod_right.measurable).indicator measurableSet_Ici

omit [ρ.InnerRegularCompactLTTop] [IsLocallyFiniteMeasure ρ] in
theorem scalar_meas (j : ℕ → Step ρ μ l b A M) (h : ℝ)
    {f : ℝ → ℝ} (mf : Measurable f) (n : ℕ) : Measurable (scalar j h f n) := by
  induction n with
  | zero => exact mf
  | succ n ih => exact kernel_meas (j n).meas _ ih

theorem product_ae (grid : Grid ρ) (j : ℕ → Step ρ μ l b A M) (hh : 0 < h) (n : ℕ)
    (v : Space ρ) {f : ℝ → ℝ} (mf : Measurable f) (e : ⇑v =ᵐ[ρ] f) :
    ⇑(rawProduct j hh n v) =ᵐ[ρ] scalar j h f n := by
  induction n with
  | zero => exact e
  | succ n ih =>
    have a := raw_ae grid (j n) hh _ (scalar_meas j h mf n) ih
    rw [Step.charge_eq] at a
    exact a

def endpoint (j : ℕ → Step ρ μ l b A M) (h : ℝ) (n : ℕ) (I J : Region) :=
  ∫ x in I.scaled h, scalar j h ((J.scaled h).indicator (fun _ => 1)) n x ∂ρ

theorem endpoint_eq (grid : Grid ρ) (j : ℕ → Step ρ μ l b A M) (hh : 0 < h) (n : ℕ)
    (I J : Region) :
    ⟪I.flag ρ hh,product j hh n (J.flag ρ hh)⟫ = exp (h^2*energySum j n)*endpoint j h n I J := by
  rw [product_eq,smul_apply,real_inner_smul_right]
  congr 1
  rw [inner_eq,endpoint,← integral_indicator (I.measurable h)]
  apply integral_congr_ae
  filter_upwards [I.flag_ae (ρ := ρ) hh,product_ae grid j hh n (J.flag ρ hh)
    (measurable_const.indicator (J.measurable h)) (J.flag_ae hh)] with x a b
  rw [a,b]
  by_cases p : x ∈ I.scaled h <;> simp [p]

#print axioms product_eq
#print axioms norm_eq
#print axioms product_ae
#print axioms endpoint_eq
end AiryODE
