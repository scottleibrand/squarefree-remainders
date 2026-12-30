import Quadratic

/-! The lead term is charged once, with the ordering restriction on the
residual still in force. The lower cutoff will be positive at every use. -/
noncomputable section
open MeasureTheory Set Filter Topology StickFour
namespace Peaks

def restrictMax (A : Set ℝ) (F : State → ℝ) (z : State) := A.indicator (fun _ => F z) z.1

def leading (s : ℝ) (F : State → ℝ) (p : ℝ) :=
  4 * charge (s-p) (before p F) / p

variable {s δ : ℝ} {F : State → ℝ} {A : Set ℝ}

lemma Safe.restrict (h : Safe F) (ha : MeasurableSet A) : Safe (restrictMax A F) :=
  h.mask (ha.preimage measurable_fst)

lemma scale_charge (b s : ℝ) (F : State → ℝ) :
    charge s (fun z => b*F z) = b*charge s F := by
  unfold charge
  rw [integral_const_mul]
  ring

theorem largest (hs : 0 < s) (h : Safe F) (ha : MeasurableSet A) (hd : 0 < δ)
    (lo : ∀ p ∈ A, δ ≤ p) :
    charge s (restrictMax A F) = (∫ p in A ∩ Ioo (0:ℝ) s, leading s F p) ∧
    IntegrableOn (leading s F) (A ∩ Ioo (0:ℝ) s) := by
  let G (z : State) := (δ/z.1) * restrictMax A F z
  have g : Safe G := by
    refine ⟨(measurable_const.div measurable_fst).mul (h.restrict ha).meas,fun z b hz => ?_⟩
    by_cases hz' : z.1 ∈ A
    · have h1 := lo _ hz'
      have h2 := hd.trans_le h1
      rw [show G z = (δ/z.1) * restrictMax A F z from rfl,norm_mul,
        Real.norm_of_nonneg (div_nonneg hd.le h2.le)]
      exact (mul_le_of_le_one_left (norm_nonneg _) ((div_le_one h2).mpr h1)).trans
        ((h.restrict ha).cap z b hz)
    simp only [G,restrictMax,indicator_of_notMem hz',mul_zero,norm_zero,sq_nonneg]
  have l : weighted s G = δ * charge s (restrictMax A F) := by
    rw [weighted,← scale_charge]
    congr 1
    funext z
    by_cases hz : z.1 ∈ A
    · have hz' := hd.trans_le (lo _ hz)
      rw [size,show G z = (δ/z.1)*restrictMax A F z from rfl,
          ← mul_assoc,mul_div_cancel₀ _ hz'.ne']
    simp only [size,G,restrictMax,indicator_of_notMem hz,mul_zero]
  have e (p : ℝ) :
      4 * charge (s-p) (before p G) = δ * (A.indicator (leading s F) p) := by
    have eq : before p G = fun z => (δ/p)*(A.indicator (fun _ => before p F z) p) := by
      funext z
      by_cases u : z.1 ≤ p
      · simp only [before,ite_eq_left u,G,restrictMax,put,max_eq_left u]
      · by_cases hp : p ∈ A <;> simp [before,u,hp]
    rw [eq,scale_charge]
    by_cases b : p ∈ A
    · simp only [indicator_of_mem b,leading]; ring
    simp [indicator_of_notMem b,charge]
  have r := quadratic_bias g hs
  rw [l,exposed,← integral_const_mul] at r
  simp_rw [e] at r
  rw [integral_const_mul,integral_indicator ha,Measure.restrict_restrict ha] at r
  refine ⟨mul_left_cancel₀ hd.ne' r,?_⟩
  have i := safe_int (s:=s) (G:=fun p => before p G)
    (before_m measurable_fst g.meas measurable_snd) (fun p _ => g.beforeS p)
  have j : IntegrableOn (fun p => 4*charge (s-p) (before p G)) (Ioo (0:ℝ) s) :=
    i.const_mul _
  simp_rw [e] at j
  have k : IntegrableOn (A.indicator (leading s F)) (Ioo (0:ℝ) s) := by
    have m := j.const_mul δ⁻¹
    simp only [inv_mul_cancel_left₀ hd.ne'] at m
    exact m
  rw [IntegrableOn,← Measure.restrict_restrict ha]
  exact (integrable_indicator_iff ha).mp k

#print axioms largest
end Peaks
