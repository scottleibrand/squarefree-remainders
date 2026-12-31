import CappedStep
import StefChord
namespace StefGeom
open Real MeasureTheory Filter Set TripleCap
noncomputable section

def gain (r : ℝ) := exp ((log 3-log r)/8)
def R := exp (log 3/8)

theorem chordLive {r : ℝ} (lo : 1 ≤ r) (hi : r ≤ 3) (A : Set ℝ) (y : ℝ) :
    (1-A.indicator (fun _ => (1:ℝ)) y)*gain r ≤
    1+(R-1)/2*(3-r)-A.indicator (fun _ => (1:ℝ)) y := by
  by_cases h : y ∈ A
  · rw [indicator_of_mem h,sub_self,zero_mul]
    have a : 1 ≤ R := Real.one_le_exp_iff.mpr (by linarith [log_three_gt_d9])
    nlinarith
  rw [indicator_of_notMem h,sub_zero,one_mul,sub_zero]
  have c := StefOrder.chord (q:=log 3/8) (d:=1/8) lo hi (by norm_num)
  rw [show log 3/8 - 1/8*log 3 = 0 by ring,exp_zero] at c
  unfold gain R
  rw [show (log 3-log r)/8 = log 3/8-1/8*log r by ring]
  linarith

def capRatio (Z : ℕ → Set ℝ) (n K : ℕ) (y : ℝ) :=
  3*complete (child Z y) n K / complete (widths Z) (n+1) K

theorem rangeRatio (Z : ℕ → Set ℝ) (ca : ∀ k, IsCompact (Z k)) (nest : Monotone Z)
    (n K : ℕ) (pos : 0 < complete (widths Z) (n+1) K) (y : ℝ) :
    1 ≤ capRatio Z n K y ∧ capRatio Z n K y ≤ 3 := by
  obtain ⟨a,b,_⟩ := completeSets Z ca nest K n zero_lt_one y
  unfold capRatio
  rw [le_div_iff₀ pos,div_le_iff₀ pos]
  constructor <;> linarith

theorem average (Z : ℕ → Set ℝ) (ca : ∀ k, IsCompact (Z k)) (nest : Monotone Z)
    (n K : ℕ) (pos : 0 < complete (widths Z) (n+1) K) {t : ℝ} (ht : 0 < t) :
    IntegrableOn (fun y => density t y*(3-capRatio Z n K y)) (Icc (-t) t) ∧
    (∫ y in Icc (-t) t, density t y*(3-capRatio Z n K y)) ≤ 15/8*(length (Z K)/t) := by
  have i : IntegrableOn (density t) (Icc (-t) t) :=
    ContinuousOn.integrableOn_Icc (by unfold density; fun_prop)
  obtain ⟨j,e⟩ := completeMean Z ca ht n K
  have eq (y) : density t y*(3-capRatio Z n K y) = density t y*3 -
      (density t y * complete (child Z y) n K)*3 / complete (widths Z) (n+1) K := by
    unfold capRatio;ring
  simp_rw [eq]
  constructor
  · exact (i.mul_const 3).sub ((j.mul_const 3).div_const _)
  · rw [integral_sub (i.mul_const 3) ((j.mul_const 3).div_const _),integral_mul_const,
      full ht,integral_div,integral_mul_const,← e,sub_le_comm,le_div_iff₀ pos]
    linarith [(completeSets Z ca nest K n ht 0).2.2]
def live (Z : ℕ → Set ℝ) (n K : ℕ) (y : ℝ) :=
  (1-(Z K).indicator (fun _ => (1:ℝ)) y)*gain (capRatio Z n K y)

theorem liveAverage (Z : ℕ → Set ℝ) (ca : ∀ k, IsCompact (Z k)) (nest : Monotone Z)
    (n K : ℕ) (pos : 0 < complete (widths Z) (n+1) K) {t : ℝ} (ht : 0 < t) :
    (∫ y in Icc (-t) t, density t y * live Z n K y) ≤
    1 + 15/16*(R-1)*(length (Z K)/t) - ∫ y in Z K ∩ Icc (-t) t, density t y := by
  have i : IntegrableOn (density t) (Icc (-t) t) :=
    ContinuousOn.integrableOn_Icc (by unfold density; fun_prop)
  obtain ⟨j,e⟩ := average Z ca nest n K pos ht
  have b := (ca K).measurableSet
  have add : IntegrableOn (fun y => density t y+(R-1)/2*(density t y*(3-capRatio Z n K y)))
      (Icc (-t) t) := i.add (j.const_mul _)
  have d (y : ℝ) (h : y ∈ Icc (-t) t) : 0 ≤ density t y := by
    unfold density
    have x := (div_le_iff₀ ht).mpr (show y ≤ 1*t by linarith [h.2])
    have z := (le_div_iff₀ ht).mpr (show -1*t ≤ y by linarith [h.1])
    exact mul_nonneg (by positivity) (by nlinarith)
  have m : (∫ y in Icc (-t) t, density t y * live Z n K y) ≤
      ∫ y in Icc (-t) t, (density t y+(R-1)/2*(density t y*(3-capRatio Z n K y))) -
        (Z K).indicator (density t) y := by
    apply integral_mono_of_nonneg _ (add.sub (i.indicator b))
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
      obtain ⟨l,r⟩ := rangeRatio Z ca nest n K pos y
      apply (mul_le_mul_of_nonneg_left (chordLive l r (Z K) y) (d y hy)).trans
      simp only [Pi.sub_apply]
      by_cases h : y ∈ Z K
      · rw [indicator_of_mem h,indicator_of_mem h];exact le_of_eq (by ring)
      · rw [indicator_of_notMem h,indicator_of_notMem h];exact le_of_eq (by ring)
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
      apply mul_nonneg (d y hy)
      unfold live gain
      exact mul_nonneg (sub_nonneg.mpr (by simp [indicator];split <;> norm_num)) (exp_pos _).le
  rw [integral_sub add (i.indicator b),integral_add i (j.const_mul _),
    integral_const_mul,full ht,setIntegral_indicator b,inter_comm] at m
  have a : 1 ≤ R := Real.one_le_exp_iff.mpr (by linarith [log_three_gt_d9])
  linarith only [m,mul_le_mul_of_nonneg_left e (sub_nonneg.mpr a)]

theorem rateMargin {v : ℝ} (hv : 0 < v) (maxv : v ≤ 9867/10000) :
    R ≤ 1148/1000 ∧ 596/1000 ≤ 3/v+1-3*R := by
  have p : R^8 = 3 := by
    unfold R
    rw [← exp_nat_mul,show (↑(8:ℕ):ℝ)*(log 3/8)=log 3 by norm_num; ring,
      exp_log (by norm_num)]
  have r : R ≤ 1148/1000 := by
    by_contra! h
    have e := pow_lt_pow_left₀ h (by norm_num) (by decide : (8:ℕ) ≠ 0)
    rw [p] at e
    norm_num at e
  have l : 304/100 ≤ 3/v := (le_div_iff₀ hv).mpr (by linarith)
  exact ⟨r,by linarith⟩

open AiryClock in
theorem cappedLocal {σ : Type*} [MeasurableSpace σ] (P : Search σ) (v : ℝ)
    (hv : 0 < v) (maxv : v ≤ 9867/10000) (x : σ) (s t : ℝ) (ht : 0 < t)
    (Z : ℕ → Set ℝ) (ca : ∀ k, IsCompact (Z k)) (nest : Monotone Z)
    (n K : ℕ) (pos : 0 < complete (widths Z) (n+1) K)
    (ha : 0 ≤ P.A x)
    (hb : P.B x * exp (-3*s) = P.A x * (63/50*(moment (Z K)/t^3)))
    (transport : (∫ y, value P y ∂P.mark x s) ≤ P.A x*
      ((∫ y in Icc (-t) t, density t y * live Z n K y) +
        63/50*(R*((∫ y in Icc (-t) t, density t y * moment (capped (Z K) (side Z K) y))/t^3)))) :
    (∫ y, value P y ∂P.mark x s) ≤ P.A x + P.B x * exp (-3*s) * (1+3/v) := by
  have sc : IsCompact (side Z K) := by
    cases K with
    | zero => exact isCompact_empty
    | succ k => exact ca k
  have sub : side Z K ⊆ Z K := by
    cases K with
    | zero => exact empty_subset _
    | succ k => exact nest (Nat.le_succ _)
  obtain ⟨hr,hd⟩ := rateMargin hv maxv
  exact localSets P v x s R _ _ t ht (ca K) sc sub ha hb (exp_pos _).le hr hd
    (liveAverage Z ca nest n K pos ht) le_rfl transport
end
end StefGeom
#print axioms StefGeom.chordLive
#print axioms StefGeom.average
#print axioms StefGeom.liveAverage
#print axioms StefGeom.cappedLocal
