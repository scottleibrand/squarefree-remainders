import ArcJoin
import TripleMeshArea

/-! Closed form for the exact mean area and drift used in the triple
clock. The antiderivative removes an entire quadrature. -/
noncomputable section
open Real Set MeasureTheory intervalIntegral
namespace AiryODE.Arc
open TripleCount TripleEntropy

variable {x v : ℝ}

theorem dx_area (h : x ∈ span) :
    HasDerivAt (fun t => t*shape t + lift t) (flatBend x) x := by
  obtain ⟨p,q⟩ := span_pos h
  have d := ((hasDerivAt_id' x).mul (dx h)).add (dlift h)
  rw [flatBend,max_eq_right h.1]
  change HasDerivAt _ (shape x) _
  convert d using 1
  field_simp
  ring

theorem flat_area : (∫ x in (0:ℝ)..3/2, flatBend x) = 3/2*log 3 := by
  have c : EqOn flatBend (fun _ => log 3) (uIcc 0 (3/2)) := by
    rw [uIcc_of_le (by norm_num : (0:ℝ) ≤ 3/2)]
    intro x h
    rw [flatBend,max_eq_left h.2,bot]
  rw [intervalIntegral.integral_congr c,intervalIntegral.integral_const,smul_eq_mul,sub_zero]

theorem area_formula (h : x ∈ span) :
    (∫ t in (0:ℝ)..x, flatBend t) = x*shape x + lift x := by
  have i := bendCont.intervalIntegrable (μ := volume) 0 (3/2)
  have j := bendCont.intervalIntegrable (μ := volume) (3/2) x
  rw [← integral_add_adjacent_intervals i j,flat_area,
    integral_eq_sub_of_hasDerivAt (fun y hy => dx_area (between span_base h hy)) j,
    show shape (3/2) = log 3 from bot,show lift (3/2)=0 by norm_num [lift]]
  ring

theorem drift_formula (p : 0 < v) (e : equation v = 0) :
    drift v = v*lift (TripleEntropy.join v)+lambda := by
  rw [drift,areaToJoin,area_formula (in_span p e),
    show shape (TripleEntropy.join v)=1/v from TripleEntropy.top p,lambda]
  field_simp
  ring

theorem drift_band (p : 0 < v) (h : v ≤ 1) (e : equation v = 0) :
    Band (drift v) 497413177711111870713200729 497413177711111870713215172 := by
  have a := (root_band p h e).mul (lift_band p h e) 128342931282569307812727844
    128342931282569307812742285 (by decide +kernel)
  rw [drift_formula p e]
  exact a.add lambda_band _ _ (by decide +kernel)

theorem inv_g : Band (1/log 3) 910239226626837393614240165 910239226626837393614240167 :=
  Band.one.div log3 _ _ (by decide +kernel)

theorem offset (p : 0 < v) (h : v ≤ 1) (e : equation v = 0) :
    Band (v-1/log 3) 76169374291048200384573424 76169374291048200384575228 :=
  (root_band p h e).sub inv_g _ _ (by decide +kernel)

theorem centre_band (p : 0 < v) (h : v ≤ 1) (e : equation v = 0) :
    Band (centre v) 153130993918472193660914388 153130993918472193660922462 :=
  (offset p h e).div (drift_band p h e) _ _ (by decide +kernel)

#print axioms area_formula
#print axioms drift_formula
#print axioms centre_band
end AiryODE.Arc
