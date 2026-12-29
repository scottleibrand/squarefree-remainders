import Rigidity.Bridge
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! Uniform quantitative estimates in the pressure induction. The
Taylor bounds, including the adjusted negative reward, are internal. -/
namespace Rigidity
open Real
noncomputable section
variable {z s x : ℝ}

def pressD (z : ℝ) := 2 * log 2 - log (2 + exp z)
def pressR (z : ℝ) := exp z / (2 + exp z)
def pressG (x : ℝ) := (7/5)*(1-exp (-(x/(7/5))))

private theorem pressMono {f : ℝ → ℝ} (h : ∀ t : ℝ, 0 ≤ t → ∃ d : ℝ,
    HasDerivAt f d t ∧ 0 ≤ d) (hx : 0 ≤ x) :
    f 0 ≤ f x := by
  have hd : DifferentiableOn ℝ f (Set.Ici 0) := fun t ht =>
    (h t ht).choose_spec.1.differentiableAt.differentiableWithinAt
  refine monotoneOn_of_deriv_nonneg (convex_Ici _) hd.continuousOn
    (hd.mono interior_subset) ?_ (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx) hx
  intro t ht
  obtain ⟨d,e,g⟩ := h t (interior_subset ht)
  rw [e.deriv]; exact g

theorem pressG_lower (hx : 0 ≤ x) :
    x - x^2 / (2*(7/5)) ≤ pressG x := by
  have le : ∀ t : ℝ, 0 ≤ t → exp (-t) ≤ 1-t+t^2/2 := by
    intro t ht
    let f (u : ℝ) := 1-u+u^2/2 - exp (-u)
    have h : f 0 ≤ f t := by
      refine pressMono (fun u hu => ?_) ht
      have a := hasDerivAt_id' u
      refine ⟨_,((a.const_sub 1).add ((a.pow 2).div_const 2)).sub (a.neg.exp),?_⟩
      norm_num
      linarith [add_one_le_exp (-u)]
    simpa [f,sub_nonneg] using h
  unfold pressG
  linear_combination (7/5) * le (x/(7/5)) (by positivity)

theorem pressG_upper (x : ℝ) : pressG x ≤ x := by
  unfold pressG
  linarith [add_one_le_exp (-(x/(7/5)))]

theorem pressR_slope (z : ℝ) (hs : 0 ≤ s) :
    pressR z ≤ pressR (z-s)+s/4 := by
  let f (t : ℝ) := pressR (z-t) + t/4
  have h : f 0 ≤ f s := by
    refine pressMono (fun t _ => ?_) hs
    have a := hasDerivAt_id' t
    have e := (a.const_sub z).exp
    refine ⟨_, (e.div (e.const_add 2) (by dsimp; positivity)).add (a.div_const 4),?_⟩
    field_simp
    nlinarith [sq_nonneg (2-exp (z-t))]
  simpa [f] using h

theorem pressD_taylor (z : ℝ) (hs : 0 ≤ s) :
    pressD z+s*pressR z-s^2/8 ≤ pressD (z-s) := by
  let f (t : ℝ) := pressD (z-t) + t^2/8 - t*pressR z
  have h : f 0 ≤ f s := by
    refine pressMono (fun t ht => ?_) hs
    have a := hasDerivAt_id' t
    have e := ((a.const_sub z).exp.const_add 2).log (by dsimp; positivity)
    refine ⟨_, ((e.const_sub (2*log 2)).add ((a.pow 2).div_const 8)).sub
      (a.mul_const (pressR z)),?_⟩
    have l := pressR_slope z ht
    unfold pressR at *
    norm_num
    rw [neg_div]
    linarith
  simp [f] at h
  linarith

theorem pressD_lower (hz : z ≤ 1/2) : 8/100 ≤ pressD z := by
  have h : exp z ≤ 5/3 :=
    (exp_le_exp.mpr hz).trans ((exp_le_two_add_div_two_sub (by norm_num)
      (by norm_num)).trans (by norm_num))
  have g := log_le_sub_one_of_pos (by positivity : 0 < (2+exp z)/(2*2))
  rw [log_div (by positivity) (by positivity),log_mul (by norm_num) (by norm_num)] at g
  unfold pressD
  linarith

theorem pressD_upper (hz : -(28/100) ≤ z) : pressD z ≤ 39/100 := by
  have h : 3 * exp (z/3) ≤ 2 + exp z := by
    have e : exp z = exp (z/3)^3 := by rw [←exp_nat_mul]; norm_num; ring
    rw [e]
    nlinarith [mul_nonneg (sq_nonneg (exp (z/3)-1))
      (show 0 ≤ exp (z/3)+2 by positivity)]
  have g := log_le_log (by positivity) h
  rw [log_mul (by norm_num) (by positivity),log_exp] at g
  unfold pressD
  linarith [log_two_lt_d9,log_three_gt_d9]

theorem pressCosts (hz : 0 ≤ z) (hu : z ≤ log 2 / (7/5))
    (hs : 0 ≤ s) (ht : s ≤ 28/100) :
    let E := pressD (z-s)
    let L := pressG E
    let M := pressD z+(s+28/1000)*pressR z
    0 ≤ E ∧ E ≤ (7/5)*(28/100) ∧ 0 ≤ L ∧ L ≤ E ∧
      M ≤ (3/2)*L ∧ M ≤ (7/5)*(28/1000)+E ∧ M ≤ 2*(7/5)*(28/1000)+L := by
  have hz' : z ≤ 1/2 := by linarith [log_two_lt_d9]
  have lo := pressD_lower (show z-s ≤ 1/2 by linarith)
  have hi := pressD_upper (show -(28/100) ≤ z-s by linarith)
  have hr : pressR z ≤ 1/2 := by
    unfold pressR
    rw [div_le_iff₀ (by positivity)]
    linarith [(exp_le_exp.mpr hz').trans
      (exp_le_two_add_div_two_sub (by norm_num) (by norm_num))]
  have h := priceReserve lo hi hr hs ht (pressD_taylor z hs) (pressG_lower (by linarith))
  refine ⟨by linarith,h.1,?_,pressG_upper _,h.2⟩
  unfold pressG
  apply mul_nonneg (by norm_num)
  exact sub_nonneg.mpr (exp_le_one_iff.mpr (by linarith))

end
end Rigidity
