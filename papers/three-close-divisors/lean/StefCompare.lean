import StefFlow
namespace StefOrder
open MeasureTheory Real Filter Topology Set

/-- One normalized first-arrival increment. Each hypothesis is local,
so the mark law, direction and scale may vary with the current state. -/
structure Segment (S : Type*) [MeasurableSpace S] (μ : Measure S) where
  r : S → ℝ
  w : S → ℝ
  h : S → ℝ
  m : S → ℝ
  U : ℝ
  V : ℝ
  p : ℝ
  n : ℝ → ℝ
  z : ℝ → ℝ
  I : ℝ → ℝ
  hu : 0 ≤ U
  hv : 0 ≤ V
  lo : ∀ x, 1 ≤ r x
  hi : ∀ x, r x ≤ 3
  kill : ∀ x, h x=0 ∨ h x=1
  hw : ∀ x, w x ≤ exp (2/1000*(log 3-log (r x)))
  wn : ∀ x, 0 ≤ w x
  mn : ∀ x, 0 ≤ m x
  il : Integrable (fun x => 3-r x) μ
  ih : Integrable h μ
  im : Integrable m μ
  iv : Integrable (fun x => (1-h x)*exp (-a0*log (r x))*w x) μ
  loss : (∫ x, 3-r x ∂μ) ≤ 5/4*U
  mom : (∫ x, m x ∂μ) ≤ 3*V+2/3*U
  hit : U-V ≤ 2*(∫ x, h x ∂μ)
  p1 : 1 ≤ p*Q0
  p2 : p ≤ Q0
  hz : Tendsto z (𝓝[>] 0) (𝓝 1)
  hj : Tendsto (fun t => I t/t) (𝓝[>] 0)
    (𝓝 (∫ x, (1-h x)*exp (-a0*log (r x))*w x*(1+2/5*m x) ∂μ))
  pieces : ∀ᶠ t in 𝓝[>] 0, exp (-((if 1 ≤ U then (1:ℝ)/1000 else 0)*t))*n t +
    b0*t*exp (-(1/1000*t))*z t ≤ p

variable {S : Type*} [MeasurableSpace S] {μ : Measure S} [IsProbabilityMeasure μ]
noncomputable def Segment.B (D : Segment S μ) (t : ℝ) :=
  if t = 0 then (1+2/5*D.V)*D.p else
  (1+2/5*D.V*exp (-3*t))*D.n t + D.I t

theorem Segment.slopeBound (D : Segment S μ) :
    ∀ r : ℝ, 0 < r → ∀ᶠ t in 𝓝[>] 0, (D.B t - D.B 0)/t < r := by
  let e : ℝ := if 1 ≤ D.U then 1/1000 else 0
  have hd : b0*(D.p-1)+e*D.p ≤ b0*(D.p-1) + if 1 ≤ D.U then D.p/1000 else 0 := by
    unfold e; split <;> linarith
  have a := checkedDrift μ D.r D.w D.h D.m _ _ _ _ D.hu D.hv D.lo D.hi D.kill
    D.hw D.wn D.mn D.il D.ih D.im D.iv D.loss D.mom D.hit D.p1 D.p2 hd
  apply localStep D.B D.n D.z D.I D.V b0 D.p e (1/1000) _ D.hv D.hz D.hj
  · simp [Segment.B]
  · filter_upwards [eventually_mem_nhdsWithin] with t ht
    simp [Segment.B,ne_of_gt (show 0 < t from ht)]
  · filter_upwards [D.pieces, eventually_mem_nhdsWithin, D.hz.eventually
      (lt_mem_nhds (show (0:ℝ)<1 by norm_num))] with t h ht hz
    have h1 : 0 < t := ht
    have h2 : 0 ≤ e := by unfold e; split <;> norm_num
    have h3 : 0 < b0 := by unfold b0; positivity
    apply envelope (mul_nonneg h2 h1.le) _ h
    exact mul_nonneg (mul_nonneg h3.le h1.le) hz.le
  · linarith only [a]

theorem compareFirst {J : ℝ → ℝ} {s : ℝ} (hs : 0 ≤ s)
    (hc : ContinuousOn J (Icc 0 s))
    (localModel : ∀ x ∈ Ico 0 s, ∃ (D : Segment S μ) (k : ℝ), 0 < k ∧
      ∀ᶠ h in 𝓝[>] 0, J (x+h)-J x = k*(D.B h-D.B 0)) :
    J s ≤ J 0 := by
  apply integrateLocal hs hc
  intro x hx
  obtain ⟨D,k,hk,h⟩ := localModel x hx
  exact ⟨D.B,k,hk,h,D.slopeBound⟩
end StefOrder
#print axioms StefOrder.Segment.slopeBound
#print axioms StefOrder.compareFirst

namespace StefOrder
open MeasureTheory Filter Set Topology
/-- From the local geometric estimates and the two short-time branches
to the terminal bound, for any realized first-arrival model. -/
theorem terminalComparison {S X : Type*} [MeasurableSpace S] [MeasurableSpace X]
    (μ : Measure S) [IsProbabilityMeasure μ]
    (K : X → Measure X) (pay P : X → ℝ)
    (score : ℕ → X → ℝ) (terminal : X → ℝ)
    (first : ∀ a, ∃ (J : ℝ → ℝ) (s : ℝ), 0 ≤ s ∧ ContinuousOn J (Icc 0 s) ∧
      J 0 = P a ∧ J s = pay a + (∫ y, P y ∂K a) ∧
      ∀ x ∈ Ico 0 s, ∃ (D : Segment S μ) (k : ℝ), 0 < k ∧
        ∀ᶠ h in 𝓝[>] 0, J (x+h)-J x = k*(D.B h-D.B 0))
    (pos : ∀ x, 0 ≤ P x)
    (base : ∀ x, score 0 x = pay x)
    (nn : ∀ n x, 0 ≤ score n x)
    (integrable : ∀ x, Integrable P (K x))
    (step : ∀ n x, score (n+1) x = pay x + ∫ y, score n y ∂K x)
    (conv : ∀ x, Tendsto (fun n => score n x) atTop (𝓝 (terminal x))) :
    ∀ x, terminal x ≤ P x := by
  have one : ∀ x, pay x + (∫ y, P y ∂K x) ≤ P x := by
    intro x
    obtain ⟨J,s,hs,hc,h0,h1,h⟩ := first x
    rw [← h0, ← h1]
    exact compareFirst hs hc h
  apply unroll K pay P score _ nn integrable one (fun n x => (step n x).le) terminal conv
  intro x
  rw [base]
  exact (le_add_of_nonneg_right (integral_nonneg pos)).trans (one x)
end StefOrder
#print axioms StefOrder.terminalComparison
