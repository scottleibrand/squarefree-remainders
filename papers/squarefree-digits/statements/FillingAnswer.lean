import FillingSlack
import FillingWindows
import PresetLaw

/-! Prescribe every bit except any fixed positive fraction, wherever
placed. The same result covers arbitrary rankings and the no-success
event via Forecast.first_short and Forecast.none_short. -/
namespace Preset
open Finset ZMod AddChar BinaryLayer
open scoped ComplexConjugate Classical
noncomputable section
set_option maxHeartbeats 1400000
variable {D : ℕ} [NeZero D] {H k i j b r l m a n p : ℕ} {s t u v : Finset ℕ}

namespace Filling
open RadicalSieve
open BinaryLayer.Switch
variable {U : ℝ} {K d q N Z : ℕ} {x y : ℤ}


open Forecast

theorem from_sharp (src : Pack.Source.SharpHigherAbc) (ε : ℝ) (ep : 0 < ε) :
    conclusion (fraction ε) ∧ transfer (fraction ε) := by
  have abc := Pack.from_sharp src
  have rem : Defect.RemInput := fun B {_} dp => Pack.budget abc B dp
  have caps := Switch.caps rem.cap
  obtain ⟨g,v⟩ := slack ep
  have ap : 0 < 4*(g+1) := by positivity
  have win := windows (RadicalSieve.Packing.from_abc abc) g
  refine ⟨restrict (fixed caps win ap) v,?_⟩
  intro η dp
  obtain ⟨W,h⟩ := Forecast.any caps win ap η dp
  refine ⟨W,?_⟩
  intro B bw
  obtain ⟨J,t⟩ := h B bw
  exact ⟨J,fun H s A R big freq => t H s A R big (v H s.card freq)⟩

theorem half_digits (src : Pack.Source.SharpHigherAbc) :
    conclusion (fun H f => H ≤ 2*f) := by
  refine restrict (from_sharp src (1/2) (by norm_num)).1 ?_
  intro H f h
  unfold fraction
  have z : (H:ℝ) ≤ 2*f := by exact_mod_cast h
  linarith

#print axioms from_sharp
#print axioms half_digits
end Filling

end
end Preset
