import FirstBudget

/-! Exact second moment of every fixed-location score, for any finite
list of marked lengths. Repetitions are retained in the recursion. -/
noncomputable section
open MeasureTheory Set Filter Topology StickFour
namespace Peaks

def pack : List ℝ → State → State
  | [], z => z
  | p::ps, z => put p (pack ps z)

def score (s : ℝ) : List ℝ → ℝ → ℝ → ℝ
  | [], x,y => roof s x y
  | p::ps, x,y => score s ps x y + score s ps (x-p) (y-p) +
      (score s ps x (y-p) + score s ps (x-p) y)

lemma pack_m (ps : List ℝ) : Measurable (pack ps) := by
  induction ps with
  | nil => exact measurable_id
  | cons p ps ih => exact put_m measurable_const ih

lemma pack_box (ps : List ℝ) {z : State} {B : ℝ} (hz : Box z.2 B) :
    Box (pack ps z).2 B := by
  induction ps with
  | nil => exact hz
  | cons p ps ih => exact ih.shift _

lemma Safe.packed {F : State → ℝ} (hf : Safe F) (ps : List ℝ) :
    Safe (fun z => F (pack ps z)) :=
  ⟨hf.meas.comp (pack_m ps),fun _ _ h => hf.cap _ _ (pack_box ps h)⟩

lemma cross_safe (x y : ℝ) : Safe (cross x y) := by
  refine ⟨((ContinuousMap.measurable_eval _).comp measurable_snd).mul
    ((ContinuousMap.measurable_eval _).comp measurable_snd),fun z B h => ?_⟩
  rw [cross,norm_mul,Real.norm_of_nonneg (h _).1,Real.norm_of_nonneg (h _).1,sq]
  exact mul_le_mul (h _).2 (h _).2 (h _).1 h.nn

theorem score_exact {s : ℝ} (hs : 0 < s) (ps : List ℝ) (x y : ℝ) :
    4^ps.length * charge s (fun z => cross x y (pack ps z)) = score s ps x y := by
  induction ps generalizing x y with
  | nil => simpa only [pack,score,List.length_nil,pow_zero,one_mul] using kernel_value hs x y
  | cons p ps ih =>
    let D (u v : ℝ) (ω : Path) := cross u v (pack ps (state s ω))
    have i (u v : ℝ) : Integrable (D u v) sticks := ((cross_safe u v).packed ps).integrable hs
    have e (ω : Path) : cross x y (pack (p::ps) (state s ω)) =
        (D x y ω + D (x-p) (y-p) ω + (D x (y-p) ω + D (x-p) y ω))/4 := by
      change shift p _ x * shift p _ y = _
      rw [shift_eval,shift_eval]
      unfold D cross
      ring
    rw [score,← ih,← ih,← ih,← ih,List.length_cons,pow_succ]
    unfold charge
    simp_rw [e]
    rw [integral_div,integral_add (intAdd (i _ _) (i _ _)) (intAdd (i _ _) (i _ _)),
      integral_add (i _ _) (i _ _),integral_add (i _ _) (i _ _)]
    unfold D
    ring

lemma peak_pack (ps : List ℝ) {z : State} {B : ℝ} (hz : Box z.2 B) :
    peakSq z ≤ 4^ps.length * peakSq (pack ps z) := by
  induction ps with
  | nil => simp [pack]
  | cons p ps ih =>
    have h := pack_box ps hz
    have k := pow_le_pow_left₀ h.to_peak.nn (h.shift_lower p) 2
    rw [List.length_cons,pow_succ,mul_assoc]
    exact ih.trans (mul_le_mul_of_nonneg_left (by
      change peak (pack ps z).2 ^ 2 ≤ 4 * peak (shift p (pack ps z).2)^2
      linarith) (by positivity))

theorem peak_options {s : ℝ} (hs : 0 < s) (ps : List ℝ) (x : ℝ) :
    max (s*moment) (score s ps x x) - score s ps (1/2) (1/2) ≤
      4^ps.length * charge s (fun z => gain (pack ps z)) := by
  have i := (peak_safe.packed ps).integrable hs
  have j := (middle_safe.packed ps).integrable hs
  have u : charge s peakSq ≤ 4^ps.length*charge s (fun z => peakSq (pack ps z)) := by
    rw [← scale_charge]
    unfold charge
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg hs.le _)
    apply integral_mono_ae (peak_safe.integrable hs) (i.const_mul _)
    filter_upwards [state_box hs] with ω h
    exact peak_pack ps h.1
  have v : charge s (fun z => cross x x (pack ps z)) ≤
      charge s (fun z => peakSq (pack ps z)) := by
    unfold charge
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg hs.le _)
    apply integral_mono_ae (((cross_safe _ _).packed ps).integrable hs) i
    filter_upwards [state_box hs] with ω h
    have b := pack_box ps h.1
    rw [cross,← sq]
    exact pow_le_pow_left₀ (b _).1 (b.top x) _
  rw [charge_peak hs] at u
  rw [← score_exact hs,← score_exact hs]
  have k := max_le u (mul_le_mul_of_nonneg_left v (by positivity : (0:ℝ) ≤ 4^ps.length))
  unfold charge gain
  rw [integral_sub i j,mul_sub,mul_sub]
  exact sub_le_sub k le_rfl
#print axioms score_exact
#print axioms peak_options
end Peaks
