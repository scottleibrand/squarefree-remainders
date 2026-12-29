import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

open Real Filter Topology Set
noncomputable section
namespace PeakUpper

/-- Entries are cosine coefficient and angular frequency. -/
abbrev Terms := List (ℝ × ℝ)

def penalty (l : Terms) (a : ℝ) : ℝ :=
  (l.map fun z => 2*z.1*log (1+(z.2/a)^2)).sum

def excess (l : Terms) (a : ℝ) : ℝ :=
  (l.map fun z => z.1*(a/(a^2+z.2^2)-1/a)).sum

lemma penalty_deriv (l : Terms) {a : ℝ} (ha : 0 < a) :
    HasDerivAt (penalty l) (4 * excess l a) a := by
  unfold penalty
  induction l with
  | nil => simpa [excess] using hasDerivAt_const a (0 : ℝ)
  | cons z l ih =>
    have h := (((((hasDerivAt_const a z.2).div (hasDerivAt_id' a) ha.ne').pow 2).const_add 1).log
      (by simp only [Pi.pow_apply,Pi.div_apply]; positivity)).const_mul (2*z.1)
    simp only [excess,List.map_cons,List.sum_cons] at *
    convert h.add ih using 1
    have hp : 0 < a^2+z.2^2 := by positivity
    simp only [Pi.pow_apply, Pi.div_apply]
    field_simp
    ring_nf
    field_simp

lemma penalty_limit (l : Terms) : Tendsto (penalty l) atTop (𝓝 0) := by
  unfold penalty
  induction l with
  | nil => simp
  | cons z l ih =>
    have h : Tendsto (fun a : ℝ => z.2/a) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul z.2
    have g := (((h.pow 2).const_add 1).log (by norm_num)).const_mul (2*z.1)
    simpa using g.add ih

/-- Comparison for the normalized Laplace transform G(a) = a^4 F(a). -/
theorem comparison (l : Terms) (G L : ℝ → ℝ)
    (bound : ∀ a, 1 ≤ a → G a ∈ Icc (0:ℝ) 1)
    (ode : ∀ a, 1 ≤ a → HasDerivAt G (4*(1/a-L a)*G a) a)
    (major : ∀ a, 1 ≤ a → L a ≤ 1/a + excess l a) :
    G 1 ≤ exp (-penalty l 1) := by
  let H := fun a => G a * exp (penalty l a)
  have hd (a : ℝ) (ha : 1 ≤ a) : HasDerivAt H
      (4*(1/a-L a)*G a*exp (penalty l a)+G a*(exp (penalty l a)*(4*excess l a))) a :=
    (ode a ha).mul (penalty_deriv l (by linarith : 0 < a)).exp
  have hm : MonotoneOn H (Ici 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _)
      (fun a ha => (hd a ha).continuousAt.continuousWithinAt)
      (fun a ha => (hd a (interior_subset ha)).differentiableAt.differentiableWithinAt)
    intro a ha
    have h : 1 ≤ a := interior_subset ha
    rw [(hd a h).deriv]
    have hn := (bound a h).1
    have hx : 0 ≤ 1/a-L a+excess l a := by linarith [major a h]
    linarith only [show 0 ≤ 4*(1/a-L a+excess l a)*G a*exp (penalty l a) by positivity]
  have hb : H 1 ≤ exp 0 := by
    apply ge_of_tendsto (penalty_limit l).rexp
    filter_upwards [eventually_ge_atTop (1:ℝ)] with a ha
    exact (hm (show (1:ℝ) ∈ Ici (1:ℝ) from mem_Ici.mpr le_rfl) (mem_Ici.mpr ha) ha).trans (mul_le_of_le_one_left
      (exp_pos _).le (bound a ha).2)
  rw [exp_neg,← one_div,le_div_iff₀ (exp_pos _)]
  exact hb.trans (exp_zero.le)

#print axioms comparison
end PeakUpper
