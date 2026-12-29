import Maximizers

/-! A maximizing law gives a conserved flow at all vertices at once
for almost every tree. Its constants are independent of the law. -/
namespace Ties.Link
open MeasureTheory Filter Finset Real Rigidity
noncomputable section
variable (P : Law)

def view (w : Word) (x : PriceSpace) : PriceSpace :=
  ⟨priceShift w x.val,by
    intro u m hm M V h A hA hn
    rw [priceShift_append]
    exact x.property _ hm h A hA hn⟩

@[simp] lemma view_root (x : PriceSpace) : view [] x = x := rfl
lemma view_append (u v) (x : PriceSpace) : view (u++v) x = view v (view u x) :=
  Subtype.ext (priceShift_append _ _ _).symm
lemma view_child (w b) (x) : view (w++[b]) x = priceChild b (view w x) :=
  view_append _ _ _
lemma view_head (b w) (x) : view (b::w) x = view w (priceChild b x) :=
  view_append [b] w _
lemma view_continuous (w) : Continuous (view w) :=
  ((priceShift_cont w).comp continuous_subtype_val).subtype_mk _

theorem everywhere_ae (m : P.ratio priceRatio = blockExponent) {Q : PriceSpace → Prop}
    (h : ∀ᵐ x ∂P.ν, Q x) : ∀ᵐ x ∂P.ν, ∀ w, Q (view w x) := by
  rw [ae_all_iff]
  intro w
  induction w with
  | nil => exact h
  | cons i w ih =>
    simp_rw [view_head]
    refine child_ae P ih i ?_
    filter_upwards [transitions P m] with x y
    rw [y]
    exact predicted_pos _ _

def flow (x : PriceSpace) (w : Word) :=
  (priceAt x.val w)^(-blockExponent) * capacity (view w x) / capacity x

lemma flow_ratio (x : PriceSpace) (u v) :
    flow x (u++v) = flow x u * flow (view u x) v := by
  have m := cap_pos (view u x)
  rw [flow,flow,flow,view_append,priceAt_append,
    mul_rpow (priceAt_pos _ _).le (priceAt_pos _ _).le]
  change _ = _ * ((priceAt (priceShift u x.val) v)^(-blockExponent) * _ / _)
  field_simp

lemma flow_step (x : PriceSpace) (b) :
    flow x [b] = predicted x b := by
  rw [flow,priceAt,priceAt,mul_one]
  rfl

theorem maximizer_current (m : P.ratio priceRatio = blockExponent) :
    ∀ᵐ x ∂P.ν, Current (priceAt x.val) (flow x) blockExponent frontierCap⁻¹ frontierCap := by
  filter_upwards [everywhere_ae P m (transitions P m)] with x h
  have f := (cap_pos x).trans_le (cap_bound x).2
  refine ⟨benchmark_pos,inv_pos.mpr f,f,?_,?_,?_,?_⟩
  · rw [flow,view_root,priceAt,one_rpow,one_mul,div_self (cap_pos _).ne']
  · intro w
    rw [flow_ratio,flow_ratio,flow_step,flow_step,←h,←h,←mul_add,add_comm,
      ←Fintype.sum_bool (fun i => P.q i (view w x)),P.total,mul_one]
  · intro w
    rw [flow,←div_eq_inv_mul]
    apply le_trans (div_le_div_of_nonneg_left (rpow_nonneg (priceAt_pos x.val w).le (-blockExponent))
      (cap_pos x) (cap_bound x).2)
    apply div_le_div_of_nonneg_right _ (cap_pos _).le
    exact le_mul_of_one_le_right (rpow_nonneg (priceAt_pos _ _).le _) (cap_bound _).1
  intro w
  rw [flow,mul_comm frontierCap]
  apply le_trans (div_le_self (mul_nonneg (rpow_nonneg (priceAt_pos _ _).le _)
    (cap_pos _).le) (cap_bound _).1)
  exact mul_le_mul_of_nonneg_left (cap_bound _).2 (rpow_nonneg (priceAt_pos _ _).le _)

theorem infinite_rates_ae (m : P.ratio priceRatio = blockExponent) :
    ∀ᵐ x ∂P.ν, ¬finiteRates (priceAt x.val) := by
  filter_upwards [maximizer_current P m] with x t f
  exact (finite_gap (of_box _) ((agree _).mp x.property) t f).false

#print axioms Ties.Link.everywhere_ae
#print axioms Ties.Link.flow_ratio
#print axioms Ties.Link.maximizer_current
#print axioms Ties.Link.infinite_rates_ae
end
end Ties.Link
