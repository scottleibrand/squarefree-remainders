import CapSeed

namespace CapHistory
open MeasureTheory Real StefGeom Set PowerGate AiryClock
noncomputable section

def radiusCost (R : ℝ) := 30*(1+63/50*(2*R^3/3))
def scale (R B w m : ℝ) := radiusCost R * exp ((B+log 3-log w)/8) * exp (-m/8)
theorem scaleNN {R : ℝ} (h : 0 ≤ R) (B w m : ℝ) : 0 ≤ scale R B w m := by
  unfold scale radiusCost; positivity

theorem Model.byRadius (M : Model) (R t : ℝ) (hr : 0 ≤ R)
    (h : ∀ x ∈ M.seed, |x| ≤ R*exp t) :
    M.startCost t ≤ radiusCost R := by
  have inc : M.seed ⊆ Icc (-(R*exp t)) (R*exp t) :=
    fun x hx => abs_le.mp (h x hx)
  have z : moment M.seed ≤ moment (Icc (-(R*exp t)) (R*exp t)) := by
    apply integral_mono_measure (Measure.restrict_mono_set _ inc)
      (Filter.Eventually.of_forall (fun x => sq_nonneg x))
    exact ContinuousOn.integrableOn_Icc (by fun_prop)
  rw [centered _ (mul_nonneg hr (exp_pos _).le),mul_pow] at z
  have r : moment M.seed / exp t ^ 3 ≤ 2 * R^3 / 3 := by
    apply (div_le_iff₀ (by positivity : 0 < exp t ^ 3)).mpr
    linarith only [z]
  unfold Model.startCost radiusCost
  linarith only [r]

variable {ι : Type*} [DecidableEq ι] {v δ : ℝ}

/-- The cost outside the energy can be paid exactly once, no matter how
many eligible words tie. The second term is monotone in the energy. -/
theorem charge (D : Two v δ) (rate : v+2*δ ≤ 9867/10000)
    (T t : ℝ) (ht : t ≤ T) (i n : ℕ) (last : i+n = D.N)
    (S : Finset ι) (ne : S.Nonempty) (w : ℝ) (hw : 0 < w)
    (f : ι → ℝ) (R : ℝ) (hr : 0 ≤ R) (radius : ∀ a ∈ S, |f a| + w ≤ R*exp t)
    (k d c m B : ℝ) (budget : T+c*k+3*m ≤ (i+n:ℕ)*log 3+B)
    (supply : exp (((i:ℝ)-1)*log 3-c*d) ≤ S.card) :
    (restartModel S ne w hw f n).originalEvent D.gates T D.plan 0 n i t (initial t) ≤
      D.plan.norm n i t * scale R B w m *
        (1+exp (-2*m)*(bill S w f * exp (-c*(k-d)))) := by
  let M := restartModel S ne w hw f n
  have size : M.startCost t ≤ radiusCost R := by
    apply M.byRadius R t hr
    intro y hy
    obtain ⟨a,ha,h⟩ := (patchMem S w y f).mp hy
    have a1 := radius a ha
    have a2 := le_abs_self (f a)
    have a3 := neg_le_abs (f a)
    rw [abs_le]
    rcases h with h|h <;> rw [abs_le] at h <;> constructor <;> linarith
  have energy := lt_of_lt_of_le zero_lt_one (billBounds S ne w hw f).1
  have h := M.discounted D rate T t ht i last le_rfl k d c m B w (bill S w f) hw energy budget
    ((mul_le_mul_of_nonneg_left supply hw.le).trans (patchSupply S ne w hw f))
  have hn := (Model.normBounds D.plan n i t).1
  have r0 : 0 ≤ radiusCost R := by unfold radiusCost; positivity
  apply h.trans
  calc
    _ ≤ D.plan.norm n i t * radiusCost R * exp ((B+log 3-log w)/8) *
        (exp (-3*m/8)*(bill S w f * exp (-c*(k-d)))^(1/8:ℝ)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left size hn) (exp_pos _).le) (by positivity)
    _ ≤ _ := by
      apply (mul_le_mul_of_nonneg_left (affine m _ (by positivity :
        0 ≤ bill S w f * exp (-c*(k-d)))) (by positivity :
        0 ≤ D.plan.norm n i t * radiusCost R * exp ((B+log 3-log w)/8))).trans
      unfold scale
      exact le_of_eq (by ring)

/-- This gives an integral inequality under any finite law of observed
prefixes. No assumption of independence of selection and energy. -/
theorem integrated {A : Type*} [MeasurableSpace A] (μ : Measure A) [IsFiniteMeasure μ]
    (D : Two v δ) (rate : v+2*δ ≤ 9867/10000)
    (T : ℝ) (t : A → ℝ) (mt : Measurable t) (ht : ∀ᵐ a ∂μ, t a ≤ T)
    (i n : ℕ) (last : i+n = D.N)
    (S : Finset ι) (ne : S.Nonempty) (w : ℝ) (hw : 0 < w)
    (f : A → ι → ℝ) (mf : ∀ b ∈ S, Measurable (fun a => f a b))
    (R : ℝ) (hr : 0 ≤ R) (radius : ∀ᵐ a ∂μ, ∀ b ∈ S, |f a b| + w ≤ R*exp (t a))
    (k d c m B : ℝ) (budget : T+c*k+3*m ≤ (i+n:ℕ)*log 3+B)
    (supply : exp (((i:ℝ)-1)*log 3-c*d) ≤ S.card) :
    (∫ a, (restartModel S ne w hw (f a) n).originalEvent D.gates T D.plan 0 n i
      (t a) (initial (t a)) ∂μ) ≤
      scale R B w m * ((∫ a, D.plan.norm n i (t a) ∂μ) + exp (-2*m) *
        ∫ a, D.plan.norm n i (t a) * (bill S w (f a) * exp (-c*(k-d))) ∂μ) := by
  let F := fun a => restartModel S ne w hw (f a) n
  have endRate : (D.gates (i+(0+n))).rate = v := by
    simp [last,Two.gates,Two.rate,not_lt.mpr (D.mark.trans D.early.le)]
  have I := (Model.adaptive D.plan F (patchGraph S w f mf) n (fun _ => rfl) T 0 n i 0 t
    (fun a => initial (t a)) mt (by unfold initial; fun_prop) (fun _ => rfl) (fun _ => rfl)
    (fun _ => Nat.zero_add n |>.le) endRate).2 μ inferInstance
  let z := fun a => D.plan.norm n i (t a)
  let q := fun a => bill S w (f a)
  have mz : Measurable z := (Model.normM D.plan n i).comp mt
  have iz : Integrable z μ := by
    apply (integrable_const (1:ℝ)).mono' mz.aestronglyMeasurable
    filter_upwards with a
    have b := Model.normBounds D.plan n i (t a)
    exact (Real.norm_of_nonneg b.1).trans_le b.2
  have iq : Integrable (fun a => z a * (q a * exp (-c*(k-d)))) μ := by
    apply (integrable_const ((S.card:ℝ) * exp (-c*(k-d)))).mono'
      (mz.mul ((billMeas S w f mf).mul_const _)).aestronglyMeasurable
    filter_upwards with a
    have b := Model.normBounds D.plan n i (t a)
    have h := billBounds S ne w hw (f a)
    have e := zero_le_one.trans h.1
    dsimp only [Pi.mul_apply,z]
    rw [Real.norm_of_nonneg (mul_nonneg b.1 (mul_nonneg e (exp_pos _).le))]
    exact (mul_le_of_le_one_left (mul_nonneg e (exp_pos _).le) b.2).trans
      (mul_le_mul_of_nonneg_right h.2 (exp_pos _).le)
  rw [← integral_const_mul,← integral_add iz (iq.const_mul _),← integral_const_mul]
  apply integral_mono_ae I (((iz.add (iq.const_mul _))).const_mul _)
  filter_upwards [ht,radius] with a ha ra
  apply (charge D rate T (t a) ha i n last S ne w hw (f a) R hr ra k d c m B budget supply).trans
  dsimp only [Pi.add_apply,z,q]
  exact le_of_eq (by ring)
end
end CapHistory
#print axioms CapHistory.charge
#print axioms CapHistory.integrated
