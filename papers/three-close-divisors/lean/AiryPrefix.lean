import AiryClock
namespace AiryClock
open MeasureTheory Set Real
noncomputable section
def accept (v : ℝ) : List ℝ → ℝ → ℝ
  | [], _ => 1
  | a::bs, t => ∫ s in Ioi 0, gap v s * (if a ≤ t+s then accept v bs (t+s) else 0)

def after (v : ℝ) : List ℝ → ℝ → ℝ → ℝ
  | [], _, _ => 1
  | a::bs, t, s => if a ≤ t+s then accept v bs (t+s) else 0

variable {v : ℝ}
theorem gate {f : ℝ → ℝ} (hf : Likelihood f) (a : ℝ) :
    Likelihood (fun t => if a ≤ t then f t else 0) := by
  constructor
  · intro x y h
    dsimp
    split
    next hx => rw [ite_eq_left (hx.trans h)]; exact hf.mono h
    next => split <;> simp [hf.pos]
  · intro t; split <;> simp [hf.pos]
  · intro t; split <;> simp [hf.bound]

theorem pass {f : ℝ → ℝ} (hv : 0 < v) (hf : Likelihood f) :
    Likelihood (fun t => ∫ s in Ioi 0, gap v s * f (t+s)) := by
  have z (t : ℝ) : Likelihood (fun s => f (t+s)) :=
    ⟨fun _ _ h => hf.mono (by linarith),fun _ => hf.pos _,fun _ => hf.bound _⟩
  constructor
  · intro x y h
    apply setIntegral_mono_on (weighted (integ hv 0) (z x)) (weighted (integ hv 0) (z y))
      measurableSet_Ioi
    exact fun s _ => mul_le_mul_of_nonneg_left (hf.mono (add_le_add_left h _)) (nn hv _)
  · exact fun t => setIntegral_nonneg measurableSet_Ioi (fun s _ => mul_nonneg (nn hv s) (hf.pos _))
  · intro t
    apply le_trans _ (gap_mass hv).le
    apply setIntegral_mono_on (weighted (integ hv 0) (z t)) (integ hv 0) measurableSet_Ioi
    exact fun s _ => mul_le_of_le_one_right (nn hv s) (hf.bound _)

theorem accept_law (hv : 0 < v) (bs : List ℝ) : Likelihood (accept v bs) := by
  induction bs with
  | nil => exact ⟨fun _ _ _ => le_rfl,fun _ => zero_le_one,fun _ => le_rfl⟩
  | cons a bs ih => exact pass hv (gate ih a)

theorem after_law (hv : 0 < v) (bs : List ℝ) (t : ℝ) : Likelihood (after v bs t) := by
  cases bs with
  | nil => exact ⟨fun _ _ _ => le_rfl,fun _ => zero_le_one,fun _ => le_rfl⟩
  | cons a bs =>
    have h := gate (accept_law hv bs) a
    exact ⟨fun _ _ z => h.mono (add_le_add_right z _),fun _ => h.pos _,fun _ => h.bound _⟩

theorem total (hv : 0 < v) (bs : List ℝ) (t : ℝ) :
    (∫ s in Ioi 0, gap v s * after v bs t s) = accept v bs t := by
  cases bs with
  | nil => simpa [after,accept] using gap_mass hv
  | cons => rfl

theorem hazard_bound (hv : 0 < v) (bs : List ℝ) (t s : ℝ) (hs : 0 ≤ s) :
    gap v s * after v bs t s ≤ v * ∫ r in Ioi s, gap v r * after v bs t r := by
  apply AiryHazard.hazard hv _ ((weighted (integ hv 0) (after_law hv bs t)).mono_set (Ioi_subset_Ioi hs))
  intro r hr
  rw [mul_right_comm]
  have e : gap v s * exp (-v*(r-s)) = gap v r := by
    unfold gap
    rw [mul_assoc,← exp_add]
    ring_nf
  rw [e]
  exact mul_le_mul_of_nonneg_left ((after_law hv bs t).mono hr.le) (nn hv _)
end
end AiryClock
#print axioms AiryClock.accept_law
#print axioms AiryClock.hazard_bound
namespace AiryClock
open MeasureTheory Set Real
theorem positive {v : ℝ} (hv : 0 < v) (bs : List ℝ) (t : ℝ) : 0 < accept v bs t := by
  induction bs with
  | nil => simp [accept]
  | cons a bs ih =>
    let u := max 0 (a-t)
    let f := (Ioi u).indicator (fun s => gap v s * accept v bs t)
    have inter : Ioi (0:ℝ) ∩ Ioi u = Ioi u :=
      inter_eq_self_of_subset_right (Ioi_subset_Ioi (le_max_left _ _))
    have hi : IntegrableOn f (Ioi 0) := by
      unfold f
      rw [IntegrableOn,integrable_indicator_iff measurableSet_Ioi,IntegrableOn,
        Measure.restrict_restrict measurableSet_Ioi,inter_comm,inter]
      exact (integ hv u).mul_const _
    have pos : 0 < ∫ s in Ioi 0, f s := by
      unfold f
      rw [setIntegral_indicator measurableSet_Ioi,inter,integral_mul_const,tail hv]
      exact mul_pos (exp_pos _) ih
    rw [← total hv]
    apply pos.trans_le
    apply setIntegral_mono_on hi (weighted (integ hv _) (after_law hv (a::bs) t)) measurableSet_Ioi
    intro s hs
    by_cases h : s ∈ Ioi u
    · have ha := (le_max_right 0 (a-t)).trans (le_of_lt (show max 0 (a-t) < s from h))
      have he : a ≤ t+s := by linarith
      simp only [f,indicator_of_mem h,after,ite_eq_left he]
      exact mul_le_mul_of_nonneg_left ((accept_law hv bs).mono (le_add_of_nonneg_right (le_of_lt hs))) (nn hv s)
    · unfold f
      rw [indicator_of_notMem h]
      exact mul_nonneg (nn hv s) ((after_law hv (a::bs) t).pos _)
end AiryClock
#print axioms AiryClock.positive
