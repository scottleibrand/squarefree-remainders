import StefMark
namespace StefPrime.Compare
open Real MeasureTheory StefGeom StefOrder Filter Topology
noncomputable section

abbrev Test := ℝ → ℝ → ℝ

/-- The entire auxiliary-walk input on the upper side. Extend F to negative
remaining times continuously, for example by freezing at zero. -/
structure Soft (F : Test) : Prop where
  pos : ∀ s y, 0 < F s y
  cont : Continuous (Function.uncurry F)
  shift : ∀ s y z, F s y ≤ exp (2/1000*|z-y|)*F s z
  endpt : ∀ y, F 0 y = exp (-(1/1000)*max 0 y-(1/1000)*|y|)
  decay : ∀ y, ∃ C : ℝ, 0 < C ∧ ∀ᶠ s : ℝ in atTop, F s y ≤ C/s^((3:ℝ)/2)
  pieces : ∀ s > 0, ∀ y, ∀ᶠ h in 𝓝[>] (0:ℝ),
    exp (-((if 0 ≤ y then (1:ℝ)/1000 else 0)*h)) *
        (exp (-b0*h) * F (s-h) (y-h)) +
    b0*h * exp (-(1/1000*h)) * (exp (-b0*h)*F (s-h) (y-h+log 3)) ≤ F s y

def state (Z : Set ℝ) (t : ℝ) := log (length Z) - t
def amp (L t : ℝ) (Z : Set ℝ) :=
  30*exp 1*exp ((a0+b0)*log L)*exp (-b0*t)*exp (-a0*log (length Z))
def raw (F : Test) (L t : ℝ) (Z : Set ℝ) :=
  amp L t Z * (1+2/5*(moment Z/(exp t)^3)) * F (log L-t) (state Z t)

open scoped Classical in
def score (F : Test) (w L : ℝ) : Value := fun t S f =>
  if Apart w S f then raw F L t (zone w S f) else 0

variable {F : Test} {L t w : ℝ} {Z : Set ℝ}

lemma amp_pos (L t : ℝ) (Z : Set ℝ) : 0 < amp L t Z := by unfold amp;positivity

lemma raw_pos (sf : Soft F) (L t : ℝ) (Z : Set ℝ) : 0 < raw F L t Z := by
  have p := amp_pos L t Z
  have m : 0 ≤ moment Z := integral_nonneg fun x => sq_nonneg x
  exact mul_pos (mul_pos p (by positivity)) (sf.pos _ _)

lemma raw_cont (sf : Soft F) (L : ℝ) (Z : Set ℝ) :
    Continuous (fun t => raw F L t Z) := by
  have f : Continuous (fun t => F (log L-t) (state Z t)) :=
    sf.cont.comp (show Continuous (fun t => (log L-t,state Z t)) by unfold state;fun_prop)
  unfold raw amp
  exact Continuous.mul (by fun_prop (disch := intros; positivity)) f

lemma state_eq (hw : 0 < length Z) (t : ℝ) :
    state Z t = log (length Z/exp t) := by
  rw [log_div hw.ne' (exp_pos _).ne',log_exp,state]

lemma endpoint_eq (sf : Soft F) (hu : 0 < t) :
    exp (-a0*log t)* F 0 (log t) =
    1/t^(if t ≤ 1 then a0-1/1000 else a0+2*(1/1000)) := by
  rw [sf.endpt,← exp_add,rpow_def_of_pos hu,one_div (exp _),← exp_neg]
  split_ifs with h
  · have q := log_nonpos hu.le h
    rw [max_eq_left q,abs_of_nonpos q];congr 1;ring
  · have q := log_nonneg (le_of_not_ge h)
    rw [max_eq_right q,abs_of_nonneg q];congr 1;ring

lemma raw_end (sf : Soft F) (hl : 0 < L) (hz : IsCompact Z) (hw : 0 < length Z) :
    exp 1 ≤ raw F L (log L) Z := by
  have m := minMoment hz.measurableSet hz.measure_lt_top.ne
    (ContinuousOn.integrableOn_compact hz (by fun_prop))
  have v : (length Z/L)^3/12 ≤ moment Z/L^3 := by
    rw [div_pow,div_right_comm]
    exact div_le_div_of_nonneg_right m (by positivity)
  obtain ⟨_,_,a,b,_⟩ := parameters _ rfl
  have u := div_pos hw hl
  have q := terminal _ _ a0 (1/1000) u v a.le (by unfold a0;linarith)
  have k : amp L (log L) Z = 30*exp 1 * exp (-a0*log (length Z/L)) := by
    rw [amp,log_div hw.ne' hl.ne',mul_assoc (30*exp 1),mul_assoc (30*exp 1),
      ← exp_add,← exp_add]
    congr 2
    ring
  rw [raw,k,sub_self,state_eq hw,exp_log hl]
  have q' := mul_le_mul_of_nonneg_left q (show 0 ≤ 30*exp 1 by positivity)
  rw [div_eq_mul_one_div (1+2/5*(moment Z/L^3)),← endpoint_eq sf u] at q'
  convert q' using 1 <;> ring

lemma initial (sf : Soft F) (w : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ L : ℝ in atTop, score F w L 0 ∅ (fun _ => 0) ≤
      C * (L^(1-StefCount.beta)/(log L)^((3:ℝ)/2)) := by
  let Z := zone w ∅ (fun _ => 0)
  obtain ⟨C,hc,dec⟩ := sf.decay (state Z 0)
  let K := 30*exp 1*exp (-a0*log (length Z))*(1+2/5*moment Z)
  have kp : 0 < K := by
    have m : 0 ≤ moment Z := integral_nonneg fun x => sq_nonneg x
    unfold K;positivity
  refine ⟨K*C, by positivity,?_⟩
  filter_upwards [tendsto_log_atTop.eventually dec,eventually_gt_atTop 0] with L h hl
  have e : L^(1-StefCount.beta) = exp ((a0+b0)*log L) := by
    rw [rpow_def_of_pos hl];congr 1;unfold a0 b0 StefCount.beta;ring
  have upper : score F w L 0 ∅ (fun _ => 0) ≤ raw F L 0 Z := by
    unfold score;split
    · exact le_rfl
    exact (raw_pos sf _ _ _).le
  rw [e]
  apply upper.trans
  have j := mul_le_mul_of_nonneg_left h (mul_nonneg kp.le (exp_pos ((a0+b0)*log L)).le)
  simp only [raw,amp,mul_zero,exp_zero,one_pow,div_one,sub_zero]
  unfold K at *
  convert j using 1 <;> ring

end
end StefPrime.Compare
#print axioms StefPrime.Compare.raw_end
#print axioms StefPrime.Compare.initial
