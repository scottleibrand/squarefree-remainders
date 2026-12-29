import Rigidity.StationaryCone
namespace Rigidity
open MeasureTheory Finset Real Filter
open scoped CompactlySupported Topology ENNReal Classical
noncomputable section
variable {X : Type} [MetricSpace X] [CompactSpace X]
  {T : Bool → C(X,X)} {r : Bool → C(X,ℝ)} {d : ℝ}


/-- A positive normalized separating functional on edge potentials. -/
structure VarDual (T : Bool → C(X,X)) (r : Bool → C(X,ℝ)) (d : ℝ) where
  Φ : EdgePotential X →ₗ[ℝ] ℝ
  positive : ∀ a, 0 ≤ a → 0 ≤ Φ a
  unit : Φ 1 = 1
  bound : ∀ a u, (∀ x, varTest T r d a u x ≤ 1) → Φ a ≤ 0

def varWeight (hr : ∀ i x, 0 < r i x) (d : ℝ) : EdgePotential X := fun i =>
  ⟨fun x => d * log (r i x),continuous_const.mul ((r i).continuous.log (fun x => (hr i x).ne'))⟩

theorem var_constant (hr : ∀ i x, 0 < r i x) (d : ℝ) (T : Bool → C(X,X)) :
    ∃ t : ℝ, 0 < t ∧ -t • (1 : EdgePotential X) ∈ varOpen T r d := by
  let a := varWeight hr d
  refine ⟨‖a‖ + log 3,add_pos_of_nonneg_of_pos (norm_nonneg _) (log_pos (by norm_num)),
    0,fun x => ?_⟩
  have le (i : Bool) : -(‖a‖ + log 3) - d * log (r i x) ≤ -log 3 := by
    have ht := ((a i).norm_coe_le_norm x).trans (norm_le_pi_norm a i)
    have he : -(d * log (r i x)) ≤ ‖a‖ := (neg_le_abs (a i x)).trans ht
    linarith
  simp only [varTest,Pi.smul_apply,Pi.one_apply,ContinuousMap.smul_apply,smul_eq_mul,
    ContinuousMap.zero_apply,ContinuousMap.one_apply,add_zero,sub_zero,mul_one]
  refine lt_of_le_of_lt (sum_le_sum fun i _ => exp_le_exp.mpr (le i)) ?_
  rw [Fintype.sum_bool,exp_neg,exp_log (by norm_num)]
  norm_num

omit [CompactSpace X] in
theorem var_shift {a : EdgePotential X} {u : C(X,ℝ)} (ha : ∀ x, varTest T r d a u x ≤ 1)
    {ε : ℝ} (hε : 0 < ε) : a - ε • (1 : EdgePotential X) ∈ varOpen T r d := by
  refine ⟨u,fun x => ?_⟩
  have he : varTest T r d (a - ε • 1) u x = exp (-ε) * varTest T r d a u x := by
    rw [varTest,varTest,mul_sum]
    refine sum_congr rfl fun i _ => ?_
    simp only [Pi.sub_apply,Pi.smul_apply,Pi.one_apply,ContinuousMap.sub_apply,
      ContinuousMap.smul_apply,smul_eq_mul,ContinuousMap.one_apply,←exp_add]
    congr 1
    ring
  rw [he]
  exact (mul_le_of_le_one_right (exp_pos _).le (ha x)).trans_lt
    (exp_lt_one_iff.mpr (neg_neg_of_pos hε))

theorem var_separate (hr : ∀ i x, 0 < r i x) (h : spectralTest T r d) :
    Nonempty (VarDual T r d) := by
  obtain ⟨Λ,hΛ⟩ := geometric_hahn_banach_open_point varOpen_convex (varOpen_open hr)
    (varOpen_excludes hr h)
  simp only [map_zero] at hΛ
  obtain ⟨t,ht,hu⟩ := var_constant hr d T
  have hz : 0 < Λ 1 := by
    have he := hΛ _ hu
    rw [map_smul,smul_eq_mul,neg_mul,neg_lt_zero] at he
    exact pos_of_mul_pos_right he ht.le
  let Φ : EdgePotential X →ₗ[ℝ] ℝ := (Λ 1)⁻¹ • Λ.toLinearMap
  have unit : Φ 1 = 1 := inv_mul_cancel₀ hz.ne'
  have hΦ (a) (ha : a ∈ varOpen T r d) : Φ a < 0 :=
    mul_neg_of_pos_of_neg (inv_pos.mpr hz) (hΛ _ ha)
  refine ⟨⟨Φ,?_,unit,?_⟩⟩
  · intro a ha
    by_contra! hn
    let b := -t • (1 : EdgePotential X)
    have hb := hΦ b hu
    let s := Φ b / Φ a
    have hs : 0 ≤ s := (div_pos_of_neg_of_neg hb hn).le
    have e : b - s • a ∈ varOpen T r d := by
      obtain ⟨u,hh⟩ := hu
      refine ⟨u,fun x => lt_of_le_of_lt ?_ (hh x)⟩
      unfold varTest
      refine sum_le_sum fun i _ => exp_le_exp.mpr ?_
      simp only [b,Pi.sub_apply,Pi.smul_apply,ContinuousMap.sub_apply,ContinuousMap.smul_apply,
        smul_eq_mul]
      have hi : 0 ≤ a i x := ha i x
      linarith [mul_nonneg hs hi]
    have he := hΦ _ e
    rw [map_sub,map_smul Φ s,smul_eq_mul,show s = Φ b / Φ a from rfl,
      div_mul_cancel₀ _ hn.ne,sub_self] at he
    exact lt_irrefl _ he
  intro a u ha
  apply le_of_forall_pos_lt_add
  intro ε hε
  have he := hΦ _ (var_shift ha hε)
  rw [map_sub,map_smul,smul_eq_mul,unit] at he
  linarith

end
end Rigidity
