import TangentDensity
namespace Tangent
open Real MeasureTheory Finset Set
noncomputable section

variable {v η : ℝ} {b : Wall} {V : ℝ → ℝ}

def massAt (b : Wall) (t : ℝ) (V : ℝ → ℝ) (n i : ℕ) (y : ℝ) :=
  past b t i y * suffix b V n i y

def visitAt (b : Wall) (t : ℝ) (V : ℝ → ℝ) (d : ℝ) (n i : ℕ) :=
  ∫ y in Ioi (b i), massAt b t V n i y * weight d (y-b i)

def first (b : Wall) (t : ℝ) (V : ℝ → ℝ) (d : ℝ) (n : ℕ) :=
  ∑ i ∈ range (n+1), visitAt b t V d n i

theorem massEnv (h : EndLaw v η V) (b : Wall) (t : ℝ) (n i : ℕ) :
    Envelope ((v-η)/2+ -(v-η)) (massAt b t V n i) :=
  (pastEnv b t h.up i).mult (suffixEnv b h n i)

lemma markInt {d : ℝ} (hd : 0 ≤ d) {f : ℝ → ℝ} {u : ℝ}
    (hf : IntegrableOn f (Ioi u)) :
    IntegrableOn (fun y => f y * weight d (y-u)) (Ioi u) := by
  refine Integrable.mono' hf.norm (hf.aestronglyMeasurable.mul
    (show Measurable (fun y => weight d (y-u)) by unfold weight;fun_prop).aestronglyMeasurable)
    ((ae_restrict_mem measurableSet_Ioi).mono fun y hy => ?_)
  rw [norm_mul,Real.norm_of_nonneg (show 0 ≤ weight d (y-u) from (exp_pos _).le)]
  exact mul_le_of_le_one_right (norm_nonneg _) (exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hd) (sub_nonneg.mpr (le_of_lt hy))))

lemma visitInt (h : EndLaw v η V) (b : Wall) (t : ℝ) {d : ℝ} (hd : 0 ≤ d) (n i : ℕ) :
    IntegrableOn (fun y => massAt b t V n i y * weight d (y-b i)) (Ioi (b i)) :=
  markInt hd ((massEnv h b t n i).tail h.room _)

lemma visitUnit (h : EndLaw v η V) (b : Wall) (t : ℝ) {d : ℝ} (hd : 0 ≤ d)
    {n i : ℕ} (hi : i ≤ n) : visitAt b t V d n i ≤ Z b t V n := by
  rw [← zAt b t h n i hi]
  apply setIntegral_mono_on (visitInt h b t hd n i)
    ((massEnv h b t n i).tail h.room _) measurableSet_Ioi
  intro y hy
  exact mul_le_of_le_one_right ((massEnv h b t n i).nn y) (exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hd) (sub_nonneg.mpr (le_of_lt hy))))

theorem visitLate (h : EndLaw v η V) (a : Barrier v η b) (t : ℝ)
    (n i : ℕ) (late : 2*max 0 (t-b 0) ≤ i*η) :
    visitAt b t V (4*η) n i ≤ touch b t V n i * (densityLoss η/η) := by
  have e := a.small
  let f := fun x => massAt b t V n i x * weight (4*η) (x-b i)
  have z := visitInt h b t (by positivity : 0 ≤ 4*η) n i
  have it : IntegrableOn (fun x => f (b i+x)) (Ioi 0) := by
    have r := ((measurePreserving_add_left volume (b i)).integrableOn_comp_preimage
      (Homeomorph.addLeft (b i)).measurableEmbedding).mpr z
    rw [preimage_const_add_Ioi,sub_self] at r
    exact r
  unfold visitAt
  rw [shiftIoi _ _ (b i),sub_self]
  refine (setIntegral_mono_on it
    ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr e) 0).const_mul
      (touch b t V n i * densityLoss η)) measurableSet_Ioi ?_).trans_eq ?_
  · intro x hx
    unfold f massAt
    rw [add_sub_cancel_left]
    exact weightedDensity h a t n i late (le_of_lt hx)
  rw [integral_const_mul,integral_exp_mul_Ioi (neg_lt_zero.mpr e),mul_zero,exp_zero]
  ring

def firstLoss (η : ℝ) := 1+2/η+2*(densityLoss η/η)

lemma firstPos {η : ℝ} (he : 0 < η) : 0 < firstLoss η := by
  unfold firstLoss
  have z := lossPos η
  positivity
/-- The relative first moment is linear in the positive part of the
initial height, independently of the number of constraints. -/
theorem firstBound (h : EndLaw v η V) (a : Barrier v η b) (t : ℝ) (n : ℕ) :
    first b t V (4*η) n ≤ firstLoss η * (1+max 0 (t-b 0)) * Z b t V n := by
  let x := max 0 (t-b 0)
  let cut := ⌈2*x/η⌉₊
  let u := densityLoss η/η
  have he := a.small
  have hx : 0 ≤ x := le_max_left _ _
  have hu : 0 ≤ u := div_nonneg (lossPos _) he.le
  have z := zNN b t h n
  let early := fun i => if i < cut then Z b t V n else 0
  have step (i) (hi : i ∈ range (n+1)) :
      visitAt b t V (4*η) n i ≤ early i + touch b t V n i*u := by
    unfold early
    split
    · have j := Nat.le_of_lt_succ (mem_range.mp hi)
      exact (visitUnit h b t (by positivity : 0 ≤ 4*η) j).trans
        (le_add_of_nonneg_right (mul_nonneg (touchNN t h _ _) hu))
    next k =>
      rw [zero_add]
      have c : 2*x/η ≤ (i:ℝ) := (Nat.le_ceil _).trans
        (by exact_mod_cast (not_lt.mp k : cut ≤ i))
      exact visitLate h a t n i ((div_le_iff₀ he).mp c)
  have small : (∑ i ∈ range (n+1), early i) ≤ (2*x/η+1) * Z b t V n := by
    unfold early
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    have inc : ((range (n+1)).filter (fun i => i < cut)) ⊆ range cut :=
      fun _ hi => mem_range.mpr (mem_filter.mp hi).2
    have k := Finset.card_le_card inc
    rw [card_range] at k
    apply mul_le_mul_of_nonneg_right _ z
    refine le_trans (b:=(cut:ℝ)) ?_ ?_
    · exact_mod_cast k
    exact (Nat.ceil_lt_add_one (by positivity : 0 ≤ 2*x/η)).le
  apply (sum_le_sum step).trans
  rw [sum_add_distrib,←sum_mul]
  have e : v+η ≤ 2 := by linarith [h.gap,a.cap]
  have base := (boundaryCost h a.mono t n).trans (mul_le_mul_of_nonneg_right e z)
  apply (add_le_add small (mul_le_mul_of_nonneg_right base hu)).trans
  change _ ≤ (1+2/η+2*u)*(1+x)*Z b t V n
  rw [mul_right_comm (2:ℝ) (Z ..),←add_mul]
  apply mul_le_mul_of_nonneg_right _ z
  have g : 0 ≤ 2/η := by positivity
  rw [show 2*x/η=(2/η)*x by ring]
  nlinarith [mul_nonneg hu hx]

end
end Tangent
#print axioms Tangent.visitLate
#print axioms Tangent.firstBound
