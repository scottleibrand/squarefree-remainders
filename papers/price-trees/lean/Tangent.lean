import Suffix

/-! Two-sided comparison with the tangent line. The quadratic loss is
uniform on the whole real line, including outside the price band. -/
namespace Ties
open Real Set
noncomputable section

lemma gate_lip {x y : ℝ} (h : x ≤ y) : gate y - gate x ≤ (y-x)/4 := by
  let f := fun z => z/4 - gate z
  have d (z) : HasDerivAt f (1/4 - gate z*(1-gate z)) z :=
    ((hasDerivAt_id' z).div_const 4).sub (gate_deriv z)
  have m : MonotoneOn f (Icc x y) := monotoneOn_of_hasDerivWithinAt_nonneg
    (convex_Icc x y) (fun z _ => (d z).continuousAt.continuousWithinAt)
    (fun z _ => (d z).hasDerivWithinAt)
    (fun z _ => by nlinarith [sq_nonneg (gate z - 1/2)])
  have e := m (left_mem_Icc.mpr h) (right_mem_Icc.mpr h) h
  unfold f at e
  linarith

lemma local_min (f g : ℝ → ℝ) (x : ℝ) (diff : ∀ z, HasDerivAt f (g z) z)
    (lo : ∀ z, z ≤ x → g z ≤ 0) (hi : ∀ z, x ≤ z → 0 ≤ g z) (y : ℝ) : f x ≤ f y := by
  rcases le_total x y with e|e
  · have m : MonotoneOn f (Icc x y) := monotoneOn_of_hasDerivWithinAt_nonneg
      (convex_Icc x y) (fun z _ => (diff z).continuousAt.continuousWithinAt)
      (fun z _ => (diff z).hasDerivWithinAt)
      (fun z hz => hi _ (show z ∈ Icc x y from interior_subset hz).1)
    exact m (left_mem_Icc.mpr e) (right_mem_Icc.mpr e) e
  have m : AntitoneOn f (Icc y x) := antitoneOn_of_hasDerivWithinAt_nonpos
    (convex_Icc y x) (fun z _ => (diff z).continuousAt.continuousWithinAt)
    (fun z _ => (diff z).hasDerivWithinAt)
    (fun z hz => lo _ (show z ∈ Icc y x from interior_subset hz).2)
  exact m (left_mem_Icc.mpr e) (right_mem_Icc.mpr e) e

lemma tangent (x y : ℝ) :
    0 ≤ lg y - (entropy x + gate x*y) ∧
    lg y - (entropy x + gate x*y) ≤ (y-x)^2 / 8 := by
  let f := fun z => lg z - z * gate x
  have d (z) : HasDerivAt f (gate z - gate x) z :=
    (lg_deriv z).sub (by simpa only [one_mul] using (hasDerivAt_id' z).mul_const (gate x))
  have a := local_min f _ x d (fun _ h => sub_nonpos.mpr (gate_mono h))
    (fun _ h => sub_nonneg.mpr (gate_mono h)) y
  let g := fun z => (z-x)^2/8 - f z
  have d' (z) : HasDerivAt g ((z-x)/4 - (gate z - gate x)) z := by
    convert ((((hasDerivAt_id' z).sub_const x).pow 2).div_const 8).sub (d z) using 1
    ring
  have b := local_min g _ x d' (fun z h => by linarith [gate_lip h])
    (fun z h => by linarith [gate_lip h]) y
  unfold g at b
  unfold f at a b
  unfold entropy
  constructor <;> linarith

def loss (u y z : ℝ) := soft u y - response u y z

lemma loss_nonneg {u y z : ℝ} (hu : 0 < u) : 0 ≤ loss u y z := by
  have a := mul_nonneg hu.le (tangent z (y/u)).1
  rw [mul_sub,mul_add,mul_left_comm u (gate z),mul_div_cancel₀ _ hu.ne'] at a
  unfold loss soft response
  unfold lg at a
  linarith

lemma loss_le {u y x : ℝ} (hu : 0 < u) :
    loss u y (x/u) ≤ (y-x)^2/(8*u) := by
  have a := mul_le_mul_of_nonneg_left (tangent (x/u) (y/u)).2 hu.le
  rw [mul_sub,mul_add,mul_left_comm u (gate _),mul_div_cancel₀ _ hu.ne',←sub_div,
    show u * (( (y-x)/u)^2 /8) = (y-x)^2/(8*u) by field_simp] at a
  unfold loss soft response
  unfold lg at a
  linarith

lemma entropy_floor {x : ℝ} (h : x ∈ band) : 103/100 ≤ entropy x := by
  have a := (tangent x 0).2
  have s : lg 0 = log 3 := by norm_num [lg]
  have u := log_two_lt_d9
  rw [s] at a
  have b : x^2 ≤ (7/10:ℝ)^2 := by nlinarith [h.1,h.2]
  linarith [log_three_gt_d9]

#print axioms tangent
#print axioms loss_le
end
end Ties
