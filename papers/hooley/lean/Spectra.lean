import Pairs
/-! Spectral transfer without an estimate on mixed arithmetic/limit pairs. -/
noncomputable section
open MeasureTheory Set Filter Topology
namespace DeltaLimit

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
def amp (X : Ω × ℝ → ℂ) (z : Ω × ℝ) := ‖X z‖

/-- The frequency variable uses cycles (the inverse integral has no prefactor).
P is the characteristic function of the random limit. X includes smoothing. -/
structure Spectra (μ : Measure Ω) where
  X : ℕ → Ω × ℝ → ℂ
  P : Ω × ℝ → ℂ
  mx : ∀ n, Measurable (X n)
  mp : Measurable P
  K : ℝ × ℝ → ℝ
  int : Integrable K plane
  bd : ∀ n, Band μ K (amp (X n))
  unit : ∀ z, ‖P z‖ ≤ 1
  point : ∀ u, ∀ᵐ ω ∂μ, Tendsto (fun n => X n (ω,u)) atTop (𝓝 (P (ω,u)))

namespace Spectra
variable (S : Spectra μ)
lemma limitBand : Band μ S.K (amp S.P) := by
  refine Band.limit S.bd S.mp.norm (fun _ => norm_nonneg _) S.unit ?_
  intro u
  filter_upwards [S.point u] with ω h
  exact h.norm

/-- The phase can vary by at most o n u on a window. -/
structure Modulus where
  o : ℕ → ℝ → ℝ
  meas : ∀ n, Measurable (o n)
  nn : ∀ n u, 0 ≤ o n u
  two : ∀ n u, o n u ≤ 2
  small : ∀ u, Tendsto (fun n => o n u) atTop (𝓝 0)

variable (m : Modulus)
def err (n : ℕ) (z : Ω × ℝ) :=
  (‖S.X n z - S.P z‖ + m.o n z.2 * ‖S.P z‖)/3
def left (n : ℕ) (z : Ω × ℝ) := min (S.err m n z) ‖S.X n z‖
def right (n : ℕ) (z : Ω × ℝ) := min (S.err m n z) ‖S.P z‖

omit [IsProbabilityMeasure μ] in
lemma en (n z) : 0 ≤ S.err m n z := by
  have := m.nn n z.2
  unfold err
  positivity

omit [IsProbabilityMeasure μ] in
lemma em (n) : Measurable (S.err m n) :=
  (((S.mx n).sub S.mp).norm.add (((m.meas n).comp measurable_snd).mul
    S.mp.norm)).div_const _

lemma lb (n) : Band μ S.K (S.left m n) := (S.bd n).smaller
  ((S.em m n).min (S.mx n).norm) (fun z => le_min (S.en m n z) (norm_nonneg _))
  (fun _ => min_le_right _ _)
lemma rb (n) : Band μ S.K (S.right m n) := S.limitBand.smaller
  ((S.em m n).min S.mp.norm) (fun z => le_min (S.en m n z) (norm_nonneg _))
  (fun _ => min_le_right _ _)

omit [IsProbabilityMeasure μ] in
lemma cover (n z) :
    ‖S.X n z - S.P z‖ + m.o n z.2 * ‖S.P z‖ ≤
      3 * (S.left m n z + S.right m n z) := by
  have := mul_le_mul_of_nonneg_right (m.two n z.2) (norm_nonneg (S.P z))
  have := norm_sub_le (S.X n z) (S.P z)
  have := norm_nonneg (S.X n z)
  have := norm_nonneg (S.P z)
  have := S.en m n z
  unfold left right
  unfold err at *
  rw [min_def, min_def]
  split <;> split <;> linarith

omit [IsProbabilityMeasure μ] in
lemma vanish (u) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => S.left m n (ω,u)) atTop (𝓝 0) ∧
      Tendsto (fun n => S.right m n (ω,u)) atTop (𝓝 0) := by
  filter_upwards [S.point u] with ω h
  have he : Tendsto (fun n => S.err m n (ω,u)) atTop (𝓝 0) := by
    simpa [err] using (((h.sub_const (S.P (ω,u))).norm.add
      ((m.small u).mul_const ‖S.P (ω,u)‖)).div_const 3)
  have mn : min 0 ‖S.P (ω,u)‖ = 0 := min_eq_left (norm_nonneg _)
  exact ⟨mn ▸ he.min h.norm,
    mn ▸ he.min (tendsto_const_nhds (x := ‖S.P (ω,u)‖))⟩

def R (n : ℕ) (ω : Ω) := 3 * (mass (S.left m n) ω + mass (S.right m n) ω)

lemma rnn (n ω) : 0 ≤ S.R m n ω :=
  mul_nonneg (by norm_num) (add_nonneg (integral_nonneg fun _ => (S.lb m n).nn _)
    (integral_nonneg fun _ => (S.rb m n).nn _))

omit [IsProbabilityMeasure μ] in
lemma major (n ω) : S.R m n ω ^ 2 ≤
    18 * mass (S.left m n) ω ^ 2 + 18 * mass (S.right m n) ω ^ 2 := by
  unfold R
  nlinarith [sq_nonneg (mass (S.left m n) ω - mass (S.right m n) ω)]

lemma ri (n) : sqInt μ (S.R m n) := by
  have ml : StronglyMeasurable (mass (S.left m n)) :=
    StronglyMeasurable.integral_prod_right (f := fun ω u => S.left m n (ω,u))
      (S.lb m n).meas.stronglyMeasurable
  have mr : StronglyMeasurable (mass (S.right m n)) :=
    StronglyMeasurable.integral_prod_right (f := fun ω u => S.right m n (ω,u))
      (S.rb m n).meas.stronglyMeasurable
  apply ((((S.lb m n).sq S.int).const_mul 18).add
    (((S.rb m n).sq S.int).const_mul 18)).mono'
  · exact ((stronglyMeasurable_const.mul (ml.add mr)).pow 2).aestronglyMeasurable
  filter_upwards with ω
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact S.major m n ω

lemma decay : Tendsto (fun n => second μ (S.R m n)) atTop (𝓝 0) := by
  have hl := Band.vanishing (S.lb m) S.int (fun u => (S.vanish m u).mono fun _ h => h.1)
  have hr := Band.vanishing (S.rb m) S.int (fun u => (S.vanish m u).mono fun _ h => h.2)
  have t := (hl.const_mul 18).add (hr.const_mul 18)
  rw [mul_zero, add_zero] at t
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds t
    (fun n => integral_nonneg fun _ => sq_nonneg _) ?_
  intro n
  have i := ((S.lb m n).sq S.int).const_mul 18
  have j := ((S.rb m n).sq S.int).const_mul 18
  have h := integral_mono (S.ri m n) (i.add j) (S.major m n)
  simp only [Pi.add_apply] at h
  rw [integral_add i j, integral_const_mul, integral_const_mul] at h
  exact h
end Spectra
end DeltaLimit
