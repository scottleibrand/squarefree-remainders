import StickMoment

/-! Identification of all the arithmetic coefficients with actual
joint expectations in the GEM(4) model. No compactness or coupling axiom. -/
open Filter Topology Finset MeasureTheory
noncomputable section
namespace StickFour
open PrimeLogs DeltaLimit

private lemma split_short {J R : List ℕ} (hJ : Positive J) (hR : Positive R)
    (h : ∀ U : List ℕ, U.length ≤ J.length + R.length → Positive U → moments U = constant U)
    (k : ℕ) : splits (rate moments) k J R = splits (rate constant) k J R := by
  induction J generalizing R k with
  | nil =>
    rw [splits,splits,rate,rate,h R (by simp) hR]
  | cons j J ih =>
    obtain ⟨hj,hJ⟩ := positive_cons.mp hJ
    rw [List.length_cons] at h
    rw [splits,splits]
    congr 1
    · exact ih hJ hR (fun U hu => h U (by omega)) _
    exact ih hJ (positive_cons.mpr ⟨hj,hR⟩)
      (fun U hu => h U (by rw [List.length_cons] at hu; omega)) _

/-- Only the branch selecting no new position has full length. -/
private lemma split_diff {J R : List ℕ} (hJ : Positive J) (hR : Positive R)
    (h : ∀ U : List ℕ, U.length < J.length + R.length → Positive U → moments U = constant U) :
    splits (rate moments) 0 J R - splits (rate constant) 0 J R =
      rate moments 0 (J.reverse ++ R) - rate constant 0 (J.reverse ++ R) := by
  induction J generalizing R with
  | nil => rfl
  | cons j J ih =>
    obtain ⟨hj,hJ⟩ := positive_cons.mp hJ
    rw [List.length_cons] at h
    have t := split_short hJ hR (fun U hu => h U (by omega)) (0+j)
    have t' := ih hJ (positive_cons.mpr ⟨hj,hR⟩)
      (fun U hu => h U (by rw [List.length_cons] at hu; omega))
    rw [splits,splits,t,add_sub_add_left_eq_sub, t',List.reverse_cons,List.append_assoc,
      List.singleton_append]

theorem identify (J : List ℕ) (hJ : Positive J) : moments J = constant J := by
  induction J using WellFounded.induction (measure List.length).wf with
  | h J ih =>
    by_cases he : J = []
    · rw [he,moments_empty,constant_empty]
    have hs : 0 < J.sum := by
      cases J with
      | nil => contradiction
      | cons j Js =>
        have := (positive_cons.mp hJ).1
        rw [List.sum_cons]
        omega
    have h0 : (0:ℝ) < J.sum := by exact_mod_cast hs
    have e := split_diff hJ (R:=[]) (by simp [Positive])
      (fun U hu => ih U (show U.length < J.length from by simpa only
        [List.length_nil,Nat.add_zero] using hu))
    rw [List.append_nil,rate,rate,moments_reverse,constant_reverse hJ,
      List.sum_reverse,beta_zero] at e
    have h : moments J - constant J = 4 * ((moments J - constant J) *
        (1 / ((↑(3+J.sum):ℝ)+1))) := by
      calc
        _ = 4 * (splits (rate moments) 0 J [] - splits (rate constant) 0 J []) := by
          rw [mul_sub,← moments_fixed hJ,← constant_fixed hJ]
        _ = _ := by rw [e,sub_mul]
    simp only [Nat.cast_add,Nat.cast_ofNat] at h
    field_simp at h
    have e0 : (moments J - constant J) * (J.sum:ℝ) = 0 := by linarith only [h]
    exact sub_eq_zero.mp ((mul_eq_zero.mp e0).resolve_right h0.ne')

theorem prime_to_sticks (J : List ℕ) (hJ : Positive J) :
    Tendsto (fun x : ℕ => (∑ n ∈ Icc 1 x,
      weight (fun _ => 1) n * (J.map (primeMoment n x)).prod) / total (fun _ => 1) x)
      atTop (𝓝 (∫ ω, mark (power ω) J ∂sticks)) := by
  rw [← moments,identify J hJ]
  exact primeMoment_value J hJ

theorem full_mass : ∀ᵐ ω ∂sticks, (∑' i, piece ω i) = 1 := by
  have he : (∫ ω, power ω 1 ∂sticks) = 1 := by
    have h := identify [1] (by simp [Positive])
    rw [constant_augment (J:=[]) (by simp [Positive]),constant_empty] at h
    simpa only [moments,mark_cons,mark_nil,mul_one] using h
  have hi := unit_integrable (power_meas 1) (power_unit le_rfl)
  have e : (∫ ω, 1 - power ω 1 ∂sticks) = 0 := by
    rw [integral_sub (integrable_const _) hi,he]
    simp
  have h0 : (0:Path → ℝ) ≤ fun ω => 1 - power ω 1 :=
    fun ω => sub_nonneg.mpr (power_unit le_rfl ω).2
  have h := (integral_eq_zero_iff_of_nonneg h0 ((integrable_const _).sub hi)).mp e
  filter_upwards [h] with ω hω
  simpa only [power,pow_one] using (sub_eq_zero.mp hω).symm

#print axioms identify
#print axioms prime_to_sticks
#print axioms full_mass

end StickFour
