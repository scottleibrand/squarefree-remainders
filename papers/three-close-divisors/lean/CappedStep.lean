import CappedMoments
import AiryStop
namespace StefGeom
open MeasureTheory Set Real TripleCap AiryClock
noncomputable section
def side (Z : ℕ → Set ℝ) : ℕ → Set ℝ
  | 0 => ∅
  | k+1 => Z k
def widths (Z : ℕ → Set ℝ) (k : ℕ) := length (Z k)
def child (Z : ℕ → Set ℝ) (y : ℝ) (k : ℕ) := length (capped (Z k) (side Z k) y)
def expected (Z : ℕ → Set ℝ) (t : ℝ) (k : ℕ) :=
  TripleCap.next (widths Z) k -
    ∫ y in Icc (-t) t, density t y * leakage (Z k) (side Z k) y

theorem completeSets (Z : ℕ → Set ℝ) (compact : ∀ k, IsCompact (Z k))
    (nested : Monotone Z) (K n : ℕ) {t : ℝ} (ht : 0 < t) (y : ℝ) :
    complete (widths Z) (n+1) K ≤ 3 * complete (child Z y) n K ∧
    complete (child Z y) n K ≤ complete (widths Z) (n+1) K ∧
    complete (widths Z) (n+1) K - complete (expected Z t) n K ≤
      (5/8*(length (Z K)/t))*complete (widths Z) (n+1) K := by
  have sc (k) : IsCompact (side Z k) := by
    cases k with
    | zero => exact isCompact_empty
    | succ k => exact compact k
  have incl (k) : side Z k ⊆ Z k := by
    cases k with
    | zero => exact empty_subset _
    | succ k => exact nested (Nat.le_succ _)
  have width (k) : TripleCap.next (widths Z) k = length (Z k)+2*length (side Z k) := by
    cases k <;> simp [TripleCap.next,widths,side,length]
  have ff (k) (r : ℝ) : volume (sh (side Z k) r) ≠ ⊤ := by
    rw [shVol (sc k).measurableSet]; exact (sc k).measure_lt_top.ne
  apply completionStep
  · intro k _
    rw [width]
    apply central
    · exact measureReal_mono (incl k) (compact k).measure_lt_top.ne
    · have sub : Z k ⊆ capped (Z k) (side Z k) y := fun _ h => Or.inl (Or.inl h)
      exact measureReal_mono sub (measure_union_lt_top
        (measure_union_lt_top (compact k).measure_lt_top (ff k (-y)).lt_top)
        (ff k y).lt_top).ne
  · intro k _
    rw [width]
    exact sub_nonneg.mp (point (compact k).measurableSet (sc k).measurableSet
      (compact k).measure_lt_top.ne (sc k).measure_lt_top.ne y).1
  · intro k hk
    have g := cappedLoss (compact k).measurableSet (sc k).measurableSet
      (compact k).measure_lt_top.ne (sc k).measure_lt_top.ne (incl k) ht
      (show length (Z k) ≤ length (Z K) from measureReal_mono (nested hk) (compact K).measure_lt_top.ne)
    unfold expected
    rw [width,sub_sub_cancel]
    field_simp
    linarith

/-- Feed the actual quadratic hit mass and integrated capped second moment
to the stopped comparison. The chord and mark transport remain interfaces. -/
theorem localSets {σ : Type*} [MeasurableSpace σ] (P : Search σ) (v : ℝ) (x : σ)
    (s R Q N t : ℝ) (ht : 0 < t) {A B : Set ℝ}
    (ca : IsCompact A) (cb : IsCompact B) (sub : B ⊆ A)
    (ha : 0 ≤ P.A x)
    (hb : P.B x * exp (-3*s) = P.A x * (63/50*(moment A/t^3)))
    (hr0 : 0 ≤ R) (hr : R ≤ 1148/1000) (hd : 596/1000 ≤ 3/v+1-3*R)
    (chord : Q ≤ 1+15/16*(R-1)*(length A/t)-
      ∫ y in A ∩ Icc (-t) t, density t y)
    (live : N ≤ R*((∫ y in Icc (-t) t, density t y * moment (capped A B y))/t^3))
    (mark : (∫ y, value P y ∂P.mark x s) ≤ P.A x*(Q+63/50*N)) :
    (∫ y, value P y ∂P.mark x s) ≤ P.A x + P.B x * exp (-3*s) * (1+3/v) := by
  refine fromCap P v x s R (length A/t) (moment A/t^3) _ Q N ha hb
    (div_nonneg measureReal_nonneg ht.le)
    (div_nonneg (integral_nonneg (fun z => sq_nonneg z)) (by positivity))
    (quadraticHit ca ht) hr hd chord ?_ mark
  apply live.trans
  apply mul_le_mul_of_nonneg_left _ hr0
  apply (div_le_div_of_nonneg_right (quadSpread ca cb sub ht) (by positivity : 0 ≤ t^3)).trans
  exact le_of_eq (by field_simp)
theorem widthMeas {A B : Set ℝ} (a : MeasurableSet A) (b : MeasurableSet B) :
    Measurable (fun y => length (capped A B y)) := by
  have M : MeasurableSet {p : ℝ × ℝ | p.2 ∈ capped A B p.1} :=
    ((a.preimage measurable_snd).union
      (b.preimage (measurable_fst.neg.add measurable_snd))).union
      (b.preimage (measurable_fst.add measurable_snd))
  have m : Measurable (Function.uncurry (fun y x => Cluster.flag (capped A B y) x)) :=
    measurable_const.indicator M
  have h (y) : MeasurableSet (capped A B y) :=
    (a.union (shMeas b _)).union (shMeas b _)
  have r := m.lintegral_prod_right (ν:=volume)
  simp_rw [Cluster.area _ (h _)] at r
  exact r.ennreal_toReal

theorem childInt {A B : Set ℝ} (a : IsCompact A) (b : IsCompact B) (t : ℝ) :
    IntegrableOn (fun y => density t y * length (capped A B y)) (Icc (-t) t) := by
  have i : IntegrableOn (fun y => density t y*(length A+2*length B)) (Icc (-t) t) :=
    ContinuousOn.integrableOn_Icc (by unfold density; fun_prop)
  have m : Continuous (density t) := by unfold density; fun_prop
  apply i.mono' (m.measurable.mul (widthMeas a.measurableSet b.measurableSet)).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
  have h := (point a.measurableSet b.measurableSet a.measure_lt_top.ne b.measure_lt_top.ne y).1
  have pos : 0 ≤ density t y := by
    rcases lt_or_eq_of_le (show 0 ≤ t by linarith [hy.1,hy.2]) with ht|ht
    · unfold density
      have x := (div_le_iff₀ ht).mpr (show y ≤ 1*t by linarith [hy.2])
      have z := (le_div_iff₀ ht).mpr (show -1*t ≤ y by linarith [hy.1])
      exact mul_nonneg (by positivity) (by nlinarith)
    · simp [density,← ht]
  simp only [Pi.mul_apply]
  rw [Real.norm_of_nonneg (mul_nonneg pos (show 0 ≤ length (capped A B y) from measureReal_nonneg))]
  exact mul_le_mul_of_nonneg_left (sub_nonneg.mp h) pos

theorem expectedChild (Z : ℕ → Set ℝ) (compact : ∀ k, IsCompact (Z k))
    {t : ℝ} (ht : 0 < t) (k : ℕ) :
    expected Z t k = ∫ y in Icc (-t) t, density t y * child Z y k := by
  have sc : IsCompact (side Z k) := by
    cases k with
    | zero => exact isCompact_empty
    | succ j => exact compact j
  have width : TripleCap.next (widths Z) k = length (Z k)+2*length (side Z k) := by
    cases k <;> simp [TripleCap.next,widths,side,length]
  have i : IntegrableOn (density t) (Icc (-t) t) :=
    ContinuousOn.integrableOn_Icc (by unfold density; fun_prop)
  unfold expected leakage child
  simp_rw [mul_sub]
  rw [integral_sub (i.mul_const _) (childInt (compact k) sc t),integral_mul_const,
    full ht,one_mul,width]
  ring

theorem completeMean (Z : ℕ → Set ℝ) (compact : ∀ k, IsCompact (Z k))
    {t : ℝ} (ht : 0 < t) (n K : ℕ) :
    IntegrableOn (fun y => density t y * complete (child Z y) n K) (Icc (-t) t) ∧
    complete (expected Z t) n K =
      ∫ y in Icc (-t) t, density t y * complete (child Z y) n K := by
  have step (W : ℕ → ℝ) (m j : ℕ) :
      complete W (m+1) j = TripleCap.next (complete W m) j := by
    induction m generalizing W with
    | zero => rfl
    | succ m ih => exact ih (TripleCap.next W)
  induction n generalizing K with
  | zero =>
    have sc : IsCompact (side Z K) := by
      cases K with
      | zero => exact isCompact_empty
      | succ k => exact compact k
    exact ⟨childInt (compact K) sc t,expectedChild Z compact ht K⟩
  | succ n ih =>
    simp_rw [step _ n]
    cases K with
    | zero => exact ih 0
    | succ k =>
      obtain ⟨i,e⟩ := ih (k+1)
      obtain ⟨j,f⟩ := ih k
      simp only [TripleCap.next,mul_add,mul_left_comm (density t _) (2:ℝ)]
      constructor
      · exact i.add (j.const_mul 2)
      · rw [integral_add i (j.const_mul 2),integral_const_mul,e,f]
end
end StefGeom
#print axioms StefGeom.completeSets
#print axioms StefGeom.localSets
#print axioms StefGeom.completeMean
