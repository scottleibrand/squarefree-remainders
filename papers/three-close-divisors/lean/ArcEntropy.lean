import ArcIntegral
import TripleProfile

/-! Identify the auxiliary integral with the exact equation used by the
triple proof. This equality holds at every candidate in the range and
does not presume the candidate solves the equation. -/
noncomputable section
open Real Set MeasureTheory intervalIntegral
namespace AiryODE.Arc
open TripleEntropy
variable {x y s : ℝ}

def rate (s : ℝ) := 1 / shape s
theorem shape_pos (h : x ∈ span) : 0 < shape x :=
  lt_of_lt_of_le (by norm_num) (range_shape h).1
theorem shape_anti (a : x ∈ span) (b : y ∈ span) (h : x ≤ y) : shape y ≤ shape x := by
  obtain ⟨p,q⟩ := span_pos a
  obtain ⟨r,t⟩ := span_pos b
  apply log_le_log (div_pos r t)
  rw [div_le_div_iff₀ t q]
  linarith

theorem shape_log (a : x ∈ span) : shape x ≤ log 3 := by
  rw [← bot]
  exact shape_anti span_base a a.1

theorem dlift (a : x ∈ span) : HasDerivAt lift (1/(x-1)) x := by
  have p := (span_pos a).2
  have h := (((hasDerivAt_id' x).sub_const 1).const_mul (2:ℝ)).log
    (by positivity : 2*(x-1) ≠ 0)
  convert h using 1 <;> try rfl
  field_simp

theorem lift_eq (a : s ∈ span) : (∫ x in (3:ℝ)/2..s, 1/(x-1)) = lift s := by
  have c : ContinuousOn (fun x : ℝ => 1/(x-1)) span :=
    continuousOn_const.div (continuousOn_id.sub continuousOn_const)
      (fun _ h => (span_pos h).2.ne')
  rw [integral_eq_sub_of_hasDerivAt (fun x h => dlift (between span_base a h))
    (c.mono (between span_base a)).intervalIntegrable]
  norm_num [lift]

theorem trim (a : s ∈ span) (p : 1 ≤ shape s) :
    (∫ u in log 3..shape s, TripleEntropy.kernel (rate s) u) = -area (rate s) := by
  have e : EqOn (TripleEntropy.kernel (rate s)) (fun _ => (0:ℝ)) (uIcc 1 (shape s)) := by
    rw [uIcc_of_le p]
    intro u h
    have b := one_div_le_one_div_of_le (zero_lt_one.trans_le h.1) h.2
    rw [TripleEntropy.kernel,rate,max_eq_left (sub_nonpos.mpr b),zero_div]
  have z := integral_congr (μ := volume) e
  simp only [intervalIntegral.integral_const,smul_zero] at z
  have b := shape_log a
  have w := integral_add_adjacent_intervals
    ((ki (rate s)).mono_set (by rw [uIcc_of_le p,uIcc_of_le gp.le];exact Icc_subset_Icc_right b))
    ((ki (rate s)).mono_set (by rw [uIcc_of_le b,uIcc_of_le gp.le];exact Icc_subset_Icc_left p))
  rw [z,zero_add] at w
  rw [integral_symm,w,area]

theorem kernel_shape (a : x ∈ span) (b : s ∈ span) (e : x ≤ s) :
    TripleEntropy.kernel (rate s) (shape x) * -(1/(x*(x-1))) =
      reciprocal x - rate s * (1/(x-1)) := by
  obtain ⟨p,q⟩ := span_pos a
  have u := shape_pos a
  have l := one_div_le_one_div_of_le (shape_pos b) (shape_anti a b e)
  have z : exp (-shape x) = (x-1)/x := by
    rw [shape,exp_neg,exp_log (div_pos p q),inv_div]
  rw [TripleEntropy.kernel,rate,max_eq_right (sub_nonneg.mpr l),z,
    show 1-(x-1)/x=1/x by field_simp;ring,reciprocal,den]
  have h := shape_pos b
  field_simp
  ring

theorem area_eq (a : s ∈ span) (p : 1 ≤ shape s) :
    area (rate s) = rate s * lift s - primitive reciprocal s := by
  have r := between span_base a
  have z : shape '' uIcc (3/2) s ⊆ Icc 1 (log 3) := by
    rintro y ⟨x,h,rfl⟩
    have w := r h
    rw [uIcc_of_le a.1] at h
    exact ⟨p.trans (shape_anti w a h.2),shape_log w⟩
  have d : ContinuousOn (fun x => -(1/(x*(x-1)))) span :=
    (continuousOn_const.div (continuousOn_id.mul (continuousOn_id.sub continuousOn_const))
      (fun _ h => (mul_pos (span_pos h).1 (span_pos h).2).ne')).neg
  have b := integral_comp_mul_deriv' (fun x h => dx (r h)) (d.mono r) ((kc (rate s)).mono z)
  rw [show shape (3/2) = log 3 from bot,trim a p] at b
  have c : ContinuousOn (fun x : ℝ => 1/(x-1)) span :=
    continuousOn_const.div (continuousOn_id.sub continuousOn_const)
      (fun _ h => (span_pos h).2.ne')
  have v : (∫ x in 3/2..s, (TripleEntropy.kernel (rate s) ∘ shape) x * -(1/(x*(x-1)))) =
      ∫ x in 3/2..s, reciprocal x - rate s * (1/(x-1)) := by
    apply integral_congr
    intro x h
    exact kernel_shape (r h) a (by rw [uIcc_of_le a.1] at h;exact h.2)
  rw [b,integral_sub (reciprocal_cont.mono r).intervalIntegrable
    ((c.mono r).intervalIntegrable.const_mul _),intervalIntegral.integral_const_mul,lift_eq a] at v
  unfold primitive
  linarith only [v]

#print axioms lift_eq
#print axioms trim
#print axioms kernel_shape
#print axioms area_eq
end AiryODE.Arc
