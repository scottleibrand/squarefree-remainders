import AiryOperator
import Survival

/-! A uniform finite-time upper estimate for a concrete sequence of normalized
operators. Sequences are indexed in order of application to the terminal test. -/
noncomputable section
open Real Set MeasureTheory
open scoped RealInnerProductSpace
namespace AiryODE
variable {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure ℝ} {μ : Measure Ω}
  {l b A M h : ℝ} [IsProbabilityMeasure μ] [ρ.InnerRegularCompactLTTop]
  [IsLocallyFiniteMeasure ρ]

def product (j : ℕ → Step ρ μ l b A M) (hh : 0 < h) : ℕ → Space ρ →L[ℝ] Space ρ
  | 0 => ContinuousLinearMap.id ℝ _
  | n+1 => ((j n).op hh).comp (product j hh n)

theorem product_pos (j : ℕ → Step ρ μ l b A M) (hh : 0 < h) (n : ℕ)
    {v : Space ρ} (hv : Nonneg v) : Nonneg (product j hh n v) := by
  induction n with
  | zero => exact hv
  | succ n ih => exact (j n).positive hh ih

def unitCost (b A M : ℝ) := (A*(-z*b^2))^2 + err M b

omit [IsProbabilityMeasure μ] [ρ.InnerRegularCompactLTTop] [IsLocallyFiniteMeasure ρ] in
theorem Step.budget (i : Step ρ μ l b A M) (hh : 0 < h) (hu : h ≤ 1) :
    i.k h^2 + err M (i.r*h) ≤ unitCost b A M * h^3 := by
  have ha := i.law.pos
  have hA := ha.trans_le i.law.upper
  have hr := i.pos
  have hb := hr.trans_le i.dil.2
  have hz := neg_pos.mpr z_neg
  have hm := (integral_nonneg (fun x => pow_nonneg (abs_nonneg (i.Z x)) 3)).trans i.law.third
  have h1 : i.k h ≤ A*(-z*b^2)*h^2 := by
    rw [k,cost,mul_pow,← mul_assoc (-z) (i.r^2),← mul_assoc i.a]
    exact mul_le_mul_of_nonneg_right (mul_le_mul i.law.upper
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le i.dil.2 2) hz.le)
      (by positivity) hA.le) (sq_nonneg _)
  have h2 : i.k h^2 ≤ (A*(-z*b^2))^2*h^3 := by
    have a := pow_le_pow_left₀ (show 0 ≤ i.k h by unfold k cost; positivity) h1 2
    rw [mul_pow, ← pow_mul] at a
    exact a.trans (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hh.le hu (by decide)) (sq_nonneg _))
  rw [unitCost,add_mul]
  refine add_le_add h2 ?_
  unfold err
  rw [mul_pow, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le i.dil.2 3) (by positivity)) (by positivity)

def running (j : ℕ → Step ρ μ l b A M) (h : ℝ) : ℕ → ℝ
  | 0 => 0
  | n+1 => (j n).k h^2 + err M ((j n).r*h) + running j h n

omit [IsProbabilityMeasure μ] [ρ.InnerRegularCompactLTTop] [IsLocallyFiniteMeasure ρ] in
theorem running_le (j : ℕ → Step ρ μ l b A M) (hh : 0 < h) (hu : h ≤ 1) (n : ℕ) :
    running j h n ≤ (n:ℝ) * (unitCost b A M * h^3) := by
  induction n with
  | zero => simp [running]
  | succ n ih =>
    rw [running,Nat.cast_succ,add_mul,one_mul]
    linarith only [ih,(j n).budget hh hu]

def productInput (j : ℕ → Step ρ μ l b A M) (hh : 0 < h) (n : ℕ) {C : ℝ}
    (hc : 0 ≤ C) (bound : exp (running j h n) ≤ C^2) :
    NoGap.ProductBound (product j hh n) C where
  n := n
  k i := (j i).k h
  c i := err M ((j i).r*h)
  cost := running j h
  path v i := product j hh i v
  G v i := ‖(j i).raw hh (product j hh i v)‖^2
  initial _ := rfl
  final _ := rfl
  pos i _ := by
    unfold Step.k cost
    have := (j i).law.pos
    have := neg_pos.mpr z_neg
    positivity
  gpos _ _ _ := sq_nonneg _
  step _ i _ := (j i).raw_bound hh _
  norm _ i _ := (j i).normalize hh _
  zero := rfl
  add _ _ := rfl
  limit := bound
  nonneg := hc

theorem upper_product (j : ℕ → Step ρ μ l b A M) (hh : 0 < h) (hu : h ≤ 1) (n : ℕ) :
    ‖product j hh n‖ ≤ exp ((n:ℝ) * (unitCost b A M * h^3) / 2) := by
  apply NoGap.productNorm
  apply productInput j hh n (exp_pos _).le
  rw [sq,← exp_add,add_halves]
  exact exp_le_exp.mpr (running_le j hh hu n)

#print axioms product_pos
#print axioms upper_product
end AiryODE

namespace AiryODE
variable {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure ℝ} {μ : Measure Ω}
  {l b A M h T : ℝ} [IsProbabilityMeasure μ] [ρ.InnerRegularCompactLTTop]
  [IsLocallyFiniteMeasure ρ]

theorem unitCost_pos (hb : 0 < b) (ha : 0 < A) (hm : 0 ≤ M) :
    0 < unitCost b A M := by
  unfold unitCost err
  have := neg_pos.mpr z_neg
  positivity

def uniformInput (j : ℕ → Step ρ μ l b A M) (hh : 0 < h) (hu : h ≤ 1) (n : ℕ)
    (ht : n*h^3 ≤ T) (hc : 0 ≤ unitCost b A M) :
    NoGap.ProductBound (product j hh n) (exp (T*unitCost b A M/2)) := by
  apply productInput j hh n (exp_pos _).le
  rw [sq,← exp_add,add_halves]
  exact exp_le_exp.mpr ((running_le j hh hu n).trans
    (by linarith only [mul_le_mul_of_nonneg_right ht hc]))

theorem uniform_upper (j : ℕ → Step ρ μ l b A M) (hh : 0 < h) (hu : h ≤ 1) (n : ℕ)
    (ht : n*h^3 ≤ T) (hc : 0 ≤ unitCost b A M) :
    ‖product j hh n‖ ≤ exp (T*unitCost b A M/2) :=
  NoGap.productNorm (uniformInput j hh hu n ht hc)

#print axioms uniform_upper
end AiryODE
