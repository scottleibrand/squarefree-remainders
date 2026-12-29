import Softplus

/-! A quantitative lower bound for the cost of resolving a tie. -/
namespace Ties
open Real Set
noncomputable section

def band := Icc (-log 2) (log 2)

theorem gate_limits {x : ℝ} (hx : x ∈ band) :
    1/5 ≤ gate x ∧ gate x ≤ 1/2 := by
  constructor
  · apply le_trans _ (gate_mono hx.1)
    norm_num [gate,exp_neg,exp_log]
  · apply le_trans (gate_mono hx.2)
    norm_num [gate,exp_log]

theorem gate_deriv (x : ℝ) : HasDerivAt gate (gate x * (1-gate x)) x := by
  have h := (hasDerivAt_exp x).div ((hasDerivAt_exp x).const_add 2) (by positivity)
  unfold gate
  convert h using 1
  field_simp

theorem gate_separation {x y : ℝ} (hx : x ∈ band) (hy : y ∈ band) (h : x ≤ y) :
    (y-x)/10 ≤ gate y - gate x := by
  let f := fun z => gate z - z/10
  have e (z : ℝ) : HasDerivAt f (gate z * (1-gate z)-1/10) z :=
    (gate_deriv z).sub ((hasDerivAt_id' z).div_const 10)
  have hm : MonotoneOn f band := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
      (fun z _ => (e z).continuousAt.continuousWithinAt)
      (fun z _ => (e z).hasDerivWithinAt)
    intro z hz
    obtain ⟨lo,hi⟩ := gate_limits (x:=z) (interior_subset hz)
    nlinarith
  have a := hm hx hy h
  unfold f at a
  linarith

def lg (x : ℝ) := log (2+exp x)
def entropy (x : ℝ) := lg x - x*gate x

theorem lg_deriv (x : ℝ) : HasDerivAt lg (gate x) x := by
  exact (((hasDerivAt_exp x).const_add 2).log (by positivity))

theorem curvature {x y : ℝ} (hx : x ∈ band) (hy : y ∈ band) :
    entropy x + y*gate x + (y-x)^2/20 ≤ lg y := by
  let f := fun z => lg z - z*gate x - (z-x)^2/20
  have e (z : ℝ) : HasDerivAt f (gate z - gate x - (z-x)/10) z := by
    have hh := ((lg_deriv z).sub ((hasDerivAt_id' z).mul_const (gate x))).sub
      ((((hasDerivAt_id' z).sub_const x).pow 2).div_const 20)
    convert hh using 1
    ring
  have a : f x ≤ f y := by
    rcases le_total x y with h|h
    · have hm : MonotoneOn f (Icc x y) := by
        apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc x y)
          (fun z _ => (e z).continuousAt.continuousWithinAt)
          (fun z _ => (e z).hasDerivWithinAt)
        intro z hz
        obtain ⟨zx,zy⟩ := (show z ∈ Icc x y from interior_subset hz)
        exact sub_nonneg.mpr (gate_separation hx ⟨hx.1.trans zx,zy.trans hy.2⟩ zx)
      exact hm (left_mem_Icc.mpr h) (right_mem_Icc.mpr h) h
    · have hm : AntitoneOn f (Icc y x) := by
        apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc y x)
          (fun z _ => (e z).continuousAt.continuousWithinAt)
          (fun z _ => (e z).hasDerivWithinAt)
        intro z hz
        obtain ⟨zy,zx⟩ := (show z ∈ Icc y x from interior_subset hz)
        linarith [gate_separation (show z ∈ band from ⟨hy.1.trans zy,zx.trans hx.2⟩) hx zx]
      exact hm (left_mem_Icc.mpr h) (right_mem_Icc.mpr h) h
  unfold f at a
  unfold entropy
  linarith

#print axioms curvature
end
end Ties
