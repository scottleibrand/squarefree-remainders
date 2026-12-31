import GammaTilt
namespace Tangent
open Real MeasureTheory Set
noncomputable section

variable {v η s : ℝ}

lemma chooseSide (hs : 0 ≤ s) (u : ℝ) :
    ∃ d : ℝ, |d| = s ∧ d*u=s*|u| := by
  rcases le_total 0 u with h|h
  · exact ⟨s,abs_of_nonneg hs,by rw [abs_of_nonneg h]⟩
  exact ⟨-s,by rw [abs_neg,abs_of_nonneg hs],by rw [abs_of_nonpos h];ring⟩

/-- A single centered exponential tilt controls both directions of a
displacement. It retains the inverse square-root normalization. -/
theorem freeTilt (hv : 1/2 ≤ v) (v1 : v ≤ 1) (he : 0 < η) (g : η < v)
    (hs : 0 ≤ s) (sd : s ≤ 1/4) (hz : s ≤ η/2)
    (T x : ℝ) {Q : ℕ} (hq : 0 < Q) :
    v^Q * exp (v*x) * free v η T Q x ≤ tiltEnvelope v η s T x Q := by
  cases Q with
  | zero => omega
  | succ n =>
    let q : ℝ := ((n+1:ℕ):ℝ)
    obtain ⟨d,h,e⟩ := chooseSide hs (x+q/v-T)
    have h1 := abs_le.mp (h.le.trans sd)
    have r : 0 < v+d := by linarith
    have u : v+d ≤ 2 := by linarith
    have p : 0 < v := by linarith
    have hq' : 0 < q := by unfold q;positivity
    rw [freeDensity he.le g,← integral_const_mul,tiltEnvelope,show 4/η=2/(η/2) by ring]
    refine tentBound (by positivity : 0 < η/2) T x (by positivity) ?_ ?_
    · intro y hy
      have := sub_pos.mpr hy
      positivity
    intro y hy
    rw [tiltIdentity p r, tent, mul_assoc (2 / √q),←exp_add]
    refine mul_le_mul ?_ (exp_le_exp.mpr (terminalShift hv h sd hz T x y q hq'.le e))
      (exp_pos _).le (by positivity)
    rw [show q = (n:ℝ)+1 by unfold q;push_cast;rfl]
    exact (gammaPeak (sub_nonneg.mpr hy.le) r n).trans (div_le_div_of_nonneg_right u
      (sqrt_nonneg _))

end
end Tangent
#print axioms Tangent.freeTilt
