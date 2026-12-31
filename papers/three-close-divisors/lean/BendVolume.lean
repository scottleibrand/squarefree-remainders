import BendGaps
import BendLower

/-! Exact Fubini link from chronological kernels to the finite-dimensional
gap integral, including arbitrary initial height and measurable endpoint. -/
noncomputable section
open MeasureTheory Real Set
namespace AiryODE.Bend
variable {s q : ℕ → ℝ} {z : ℝ} {n : ℕ} {f : ℝ → ℝ}

theorem zero_volume : volume (univ : Set (Times 0)) = 1 := by
  simpa using (show volume (univ.pi (fun _ : Fin 0 => (univ : Set ℝ))) = 1 by
    rw [volume_pi_pi];simp)

theorem pay_integral (hz : 0 ≤ z) (hs : ∀ i < n, 0 < s i) (hq : ∀ i < n, 0 ≤ q i)
    (hf : Reward f) :
    Integrable (pay s q z n f) volume ∧ (∫ x, pay s q z n f x) = run s q f 0 n z := by
  induction n generalizing f with
  | zero =>
    have : IsFiniteMeasure (volume : Measure (Times 0)) := ⟨by rw [zero_volume];simp⟩
    have e : pay s q z 0 f = fun _ => f z := by
      funext x
      simp [pay,legal,walk,density,hz]
    rw [e,integral_const,measureReal_def,zero_volume]
    simp [run]
  | succ n ih =>
    have a := hs n (Nat.lt_succ_self _)
    have b := hq n (Nat.lt_succ_self _)
    obtain ⟨ii,eq⟩ := ih (fun i hi => hs i (by omega)) (fun i hi => hq i (by omega))
      (hf.step a b)
    let F := pay s q z (n+1) f
    let g := F ∘ (splitLast n).symm
    have m : Measurable g := (pay_meas s q z _ hf.meas).comp (splitLast n).symm.measurable
    have eq' (x : Times n) : (∫ t, g (t,x)) = pay s q z n (step (s n) (q n) f) x :=
      (pay_last_integral a b hf z x).2
    have j : Integrable g ((volume : Measure ℝ).prod (volume : Measure (Times n))) := by
      rw [integrable_prod_iff' m.aestronglyMeasurable]
      refine ⟨Filter.Eventually.of_forall fun x => (pay_last_integral a b hf z x).1,?_⟩
      have p (t : ℝ) (x : Times n) : ‖g (t,x)‖ = g (t,x) :=
        (norm_eq_abs _).trans (abs_of_nonneg (pay_nn hs hf q z _))
      simp_rw [p,eq']
      exact ii
    have h : MeasurePreserving (splitLast n).symm volume volume := (splitLast_vol n).symm
    refine ⟨(h.integrable_comp_emb (splitLast n).symm.measurableEmbedding).mp j,?_⟩
    rw [← h.integral_comp' F]
    refine (integral_prod_symm g j).trans ?_
    simp_rw [eq']
    rw [eq,run_add,run,run,Nat.zero_add]

def paths (s : ℕ → ℝ) (z : ℝ) (n : ℕ) (E : Set ℝ) : Set (Times n) :=
  {x | (∀ i, 0 ≤ x i) ∧ (∀ i ≤ n, 0 ≤ z + walk s x i) ∧ z+walk s x n ∈ E}

theorem paths_meas (s : ℕ → ℝ) (z : ℝ) (n : ℕ) {E : Set ℝ} (me : MeasurableSet E) :
    MeasurableSet (paths s z n E) := by
  have e : paths s z n E = legal s z n ∩ (fun x => z+walk s x n) ⁻¹' E := by
    ext x; simp [paths,legal,and_assoc]
  rw [e]
  exact (legal_meas _ _ _).inter (me.preimage (by fun_prop))

theorem finite_integral (hz : 0 ≤ z) (hs : ∀ i < n, 0 < s i) (hq : ∀ i < n, 0 ≤ q i)
    {E : Set ℝ} (me : MeasurableSet E) :
    IntegrableOn (density s q z) (paths s z n E) ∧
    (∫ x in paths s z n E, density s q z x) = run s q (E.indicator (fun _ => 1)) 0 n z := by
  classical
  have e : pay s q z n (E.indicator (fun _ => 1)) =
      (paths s z n E).indicator (density s q z) := by
    funext x
    by_cases l : x ∈ legal s z n
    · have p : x ∈ paths s z n E ↔ z+walk s x n ∈ E :=
        ⟨fun w => w.2.2,fun b => ⟨l.1,l.2,b⟩⟩
      by_cases w : z+walk s x n ∈ E <;> simp [pay,l,p,w]
    · have p : x ∉ paths s z n E := fun w => l ⟨w.1,w.2.1⟩
      simp [pay,l,p]
  have r := pay_integral hz hs hq (reward_flag me)
  rw [e,integrable_indicator_iff (paths_meas _ _ _ me),
    integral_indicator (paths_meas _ _ _ me)] at r
  exact r

#print axioms pay_integral
#print axioms finite_integral
end AiryODE.Bend

namespace AiryODE.Bend
variable {s q r : ℕ → ℝ} {z : ℝ} {n : ℕ} {E : Set ℝ}

/-- Increasing the charge at any subset of the arrivals makes a valid
lower comparison. It is safe to raise exceptional small or zero charges. -/
theorem charge_mono (hz : 0 ≤ z) (hs : ∀ i < n, 0 < s i) (hq : ∀ i < n, 0 ≤ q i)
    (hr : ∀ i < n, q i ≤ r i) (me : MeasurableSet E) :
    run s r (E.indicator (fun _ => 1)) 0 n z ≤
      ∫ x in paths s z n E, density s q z x := by
  have r0 (i) (hi : i < n) := (hq i hi).trans (hr i hi)
  obtain ⟨a,b⟩ := finite_integral hz hs r0 me
  rw [← b]
  apply setIntegral_mono_on a (finite_integral hz hs hq me).1 (paths_meas _ _ _ me)
  intro x hx
  unfold density
  apply mul_le_mul_of_nonneg_left
  · apply exp_le_exp.mpr
    apply Finset.sum_le_sum
    intro i hi
    exact mul_le_mul_of_nonneg_right (neg_le_neg (hr i (Finset.mem_range.mp hi)))
      (hx.2.1 _ (Finset.mem_range.mp hi))
  · exact Finset.prod_nonneg fun i hi =>
      mul_nonneg (inv_nonneg.mpr (hs i (Finset.mem_range.mp hi)).le) (exp_pos _).le

def reciprocal (s : ℕ → ℝ) (i : ℕ) := (s (i+1))⁻¹ - (s i)⁻¹

theorem reciprocal_nn (a : Antitone s) (pos : ∀ i, 0 < s i) (i : ℕ) :
    0 ≤ reciprocal s i :=
  sub_nonneg.mpr (by simpa only [one_div] using
    one_div_le_one_div_of_le (pos _) (a (Nat.le_succ i)))

#print axioms charge_mono
#print axioms reciprocal_nn
end AiryODE.Bend
