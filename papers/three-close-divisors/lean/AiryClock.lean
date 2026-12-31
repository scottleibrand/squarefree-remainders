import AiryHazard
import TripleCap

namespace AiryClock
open MeasureTheory Real Set
noncomputable section
def gap (v s : ℝ) := v * exp (-v*s)
def paid (v t s : ℝ) := if t < s then exp (-3*t)*gap v s else gap (v+3) s
variable {v t : ℝ}
lemma nn (hv : 0 < v) (s : ℝ) : 0 ≤ gap v s := by unfold gap; positivity
lemma integ (hv : 0 < v) (t : ℝ) : IntegrableOn (gap v) (Ioi t) :=
  (integrableOn_exp_mul_Ioi (neg_neg_of_pos hv) t).const_mul v
lemma tail (hv : 0 < v) (t : ℝ) : ∫ s in Ioi t, gap v s = exp (-v*t) := by
  unfold gap
  rw [integral_const_mul,integral_exp_mul_Ioi (neg_neg_of_pos hv),neg_div_neg_eq,
      mul_div_cancel₀ _ hv.ne']
lemma gap_mass (hv : 0 < v) : ∫ s in Ioi 0, gap v s = 1 := by simp [tail hv]
lemma paid_nn (hv : 0 < v) (t s : ℝ) : 0 ≤ paid v t s := by
  unfold paid
  split
  · exact mul_nonneg (exp_pos _).le (nn hv _)
  · exact nn (by linarith) _

theorem paid_law (hv : 0 < v) (ht : 0 ≤ t) :
    IntegrableOn (paid v t) (Ioi 0) ∧ (∫ s in Ioi 0, paid v t s) = 1 := by
  have hp : 0 < v+3 := by linarith
  let f := fun s => exp (-3*t)*gap v s - gap (v+3) s
  have hf : IntegrableOn f (Ioi t) := ((integ hv t).const_mul _).sub (integ hp t)
  have ht' : Ioi (0:ℝ) ∩ Ioi t = Ioi t := inter_eq_self_of_subset_right (Ioi_subset_Ioi ht)
  have hi : IntegrableOn ((Ioi t).indicator f) (Ioi 0) := by
    rw [IntegrableOn,integrable_indicator_iff measurableSet_Ioi,IntegrableOn,
      Measure.restrict_restrict measurableSet_Ioi,inter_comm,ht']
    exact hf
  have eq : paid v t = fun s => gap (v+3) s + (Ioi t).indicator f s := by
    ext s
    by_cases h : t < s <;> simp [paid,indicator,f,h]
  rw [eq]
  refine ⟨(integ hp _).add hi, ?_⟩
  rw [integral_add (integ hp _) hi,gap_mass hp,setIntegral_indicator measurableSet_Ioi,ht']
  unfold f
  rw [integral_sub ((integ hv _).const_mul _) (integ hp _), integral_const_mul,
      tail hv,tail hp,← exp_add,show -3*t+-v*t=-(v+3)*t by ring,sub_self,add_zero]

lemma tilt (hv : 0 < v) (s : ℝ) :
    gap (v+3) s = gap v s * ((1+3/v)*exp (-3*s)) := by
  unfold gap
  rw [show -(v+3)*s= -v*s+-3*s by ring,exp_add]
  field_simp

theorem crossing (hv : 0 < v) (ht : 0 ≤ t) :
    ∃ u : ℝ, ∀ s : ℝ, (s ≤ u → gap v s ≤ paid v t s) ∧
      (u < s → paid v t s ≤ gap v s) := by
  let a := 1+3/v
  have ha : 0 < a := by unfold a; positivity
  refine ⟨min t (log a/3), fun s => ?_⟩
  unfold paid
  split
  next h =>
    exact ⟨fun z => False.elim (not_le.mpr h (le_min_iff.mp z).1),
      fun _ => mul_le_of_le_one_left (nn hv _) (exp_le_one_iff.mpr (by linarith))⟩
  next h =>
    rw [tilt hv]
    constructor
    · intro z
      apply le_mul_of_one_le_right (nn hv _)
      change 1 ≤ a * _
      rw [← exp_log ha,← exp_add,one_le_exp_iff]
      linarith [(le_min_iff.mp z).2]
    · intro z
      apply mul_le_of_le_one_right (nn hv _)
      change a * _ ≤ 1
      rw [← exp_log ha,← exp_add,exp_le_one_iff]
      rcases min_lt_iff.mp z with e|e <;> linarith

structure Likelihood (L : ℝ → ℝ) : Prop where
  mono : Monotone L
  pos : ∀ s, 0 ≤ L s
  bound : ∀ s, L s ≤ 1

variable {L : ℝ → ℝ}
lemma weighted {f : ℝ → ℝ} (hf : IntegrableOn f (Ioi 0)) (hL : Likelihood L) :
    IntegrableOn (fun s => f s * L s) (Ioi 0) := by
  apply hf.norm.mono'
  · exact hf.aestronglyMeasurable.mul hL.mono.measurable.aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun s => by
      rw [norm_mul,Real.norm_of_nonneg (hL.pos s)]
      exact mul_le_of_le_one_right (norm_nonneg _) (hL.bound s)

/-- The conditional survival calculation via one crossing, with no derivative of a
conditional density. The likelihood need not be continuous or strictly positive. -/
theorem discount (hv : 0 < v) (ht : 0 ≤ t) (hL : Likelihood L) :
    (∫ s in Ioi 0, paid v t s * L s) ≤ ∫ s in Ioi 0, gap v s * L s := by
  obtain ⟨u, hu⟩ := crossing hv ht
  have hi := (paid_law hv ht).1
  have hg := integ hv 0
  have h : (∫ s in Ioi 0, paid v t s * L s - gap v s * L s) ≤
      ∫ s in Ioi 0, (paid v t s - gap v s) * L u := by
    apply setIntegral_mono_on ((weighted hi hL).sub (weighted hg hL))
      ((hi.sub hg).mul_const _) measurableSet_Ioi
    intro s _
    simp only [Pi.sub_apply]
    rw [← sub_mul]
    rcases le_or_gt s u with z|z
    · exact mul_le_mul_of_nonneg_left (hL.mono z) (sub_nonneg.mpr ((hu s).1 z))
    · exact mul_le_mul_of_nonpos_left (hL.mono z.le) (sub_nonpos.mpr ((hu s).2 z))
  rw [integral_sub (weighted hi hL) (weighted hg hL),integral_mul_const,integral_sub hi hg,
    gap_mass hv,(paid_law hv ht).2,sub_self,zero_mul] at h
  exact sub_nonpos.mp h

/-- The time stop pays A+B exp(-3t). For a jump at s≤t the drift allows
a mean post-jump potential of A+B exp(-3s)(1+3/v). -/
theorem oneStep (hv : 0 < v) (ht : 0 ≤ t) (hL : Likelihood L) (A B : ℝ) (hb : 0 ≤ B)
    (F : ℝ → ℝ) (hF : IntegrableOn F (Ioi 0))
    (stop : ∀ s, t < s → F s ≤ gap v s * L s * (A+B*exp (-3*t)))
    (jump : ∀ s, 0 < s → s ≤ t →
      F s ≤ gap v s * L s * (A+B*exp (-3*s)*(1+3/v))) :
    (∫ s in Ioi 0, F s) ≤ (∫ s in Ioi 0, gap v s * L s)*(A+B) := by
  have u := weighted (integ hv 0) hL
  have z := weighted (paid_law hv ht).1 hL
  have h : (∫ s in Ioi 0, F s) ≤
      ∫ s in Ioi 0, gap v s * L s * A + paid v t s * L s * B := by
    apply setIntegral_mono_on hF ((u.mul_const A).add (z.mul_const B)) measurableSet_Ioi
    intro s hs
    simp only [Pi.add_apply]
    unfold paid
    split
    next h => exact (stop s h).trans_eq (by ring)
    next h =>
      rw [tilt hv]
      exact (jump s hs (le_of_not_gt h)).trans_eq (by ring)
  rw [integral_add (u.mul_const A) (z.mul_const B),integral_mul_const,integral_mul_const] at h
  rw [mul_add]
  exact h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right (discount hv ht hL) hb))

end
end AiryClock
#print axioms AiryClock.paid_law
#print axioms AiryClock.discount
#print axioms AiryClock.oneStep
