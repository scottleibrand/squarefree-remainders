import Rigidity.StationaryApprox
namespace Rigidity
open MeasureTheory Finset Real Filter
open scoped CompactlySupported Topology ENNReal Classical
noncomputable section
variable {X : Type} [MetricSpace X] [CompactSpace X]
  {T : Bool → C(X,X)} {r : Bool → C(X,ℝ)} {d : ℝ}
variable [MeasurableSpace X] [BorelSpace X]

namespace StationaryLaw
variable (P : StationaryLaw T)


theorem approximate {ε : ℝ} (hε : 0 < ε) :
    ∃ g : EdgePotential X, (∫ x, P.err g x ∂P.ν) ≤ 2*ε := by
  have h (i : Bool) : ∃ g : C(X,ℝ), (∫ x, |P.q i x - g x| ∂P.ν) ≤ ε := by
    obtain ⟨g,_,hg,hc,_⟩ := (P.q_int i).exists_hasCompactSupport_integral_sub_le hε
    refine ⟨⟨g,hc⟩,?_⟩
    change (∫ x, |P.q i x - g x| ∂P.ν) ≤ ε
    simpa only [Real.norm_eq_abs] using hg
  choose g hg using h
  refine ⟨g,?_⟩
  have hi (i : Bool) : Integrable (fun x => |P.q i x - g i x|) P.ν :=
    ((P.q_int i).sub (var_integrable (g i).continuous)).abs
  unfold err
  rw [integral_finsetSum _ (fun i _ => hi i),Fintype.sum_bool]
  linarith [hg true,hg false]

theorem code_close {δ : ℝ} (hδ : 0 < δ) :
    ∃ a : EdgePotential X, (∀ x, ∑ i, exp (a i x) = 1) ∧
      -(P.entropy) - P.expected a ≤ 4*δ := by
  have hs : 0 < (1+δ⁻¹) := by positivity
  obtain ⟨g,hg⟩ := P.approximate (div_pos hδ hs)
  let a := varCode g hδ
  refine ⟨a,varCode_mass g hδ,?_⟩
  have h := integral_mono (P.pointH_int.neg.sub (P.mix_int a))
    ((integrable_const (2*δ)).add ((P.err_int g).const_mul (1+δ⁻¹))) (P.code_point g hδ)
  simp only [Pi.sub_apply,Pi.neg_apply,Pi.add_apply] at h
  rw [integral_sub (f:=fun x => -P.pointH x) P.pointH_int.neg (P.mix_int a),integral_neg,integral_add
    (integrable_const (2*δ)) ((P.err_int g).const_mul (1+δ⁻¹)),integral_const_mul,
    integral_const] at h
  simp only [probReal_univ,one_smul] at h
  rw [integral_const_mul (1+δ⁻¹)] at h
  have ht := mul_le_mul_of_nonneg_left hg hs.le
  rw [mul_left_comm,mul_div_cancel₀ _ hs.ne'] at ht
  exact h.trans (by linarith)

theorem dual_entropy {b : ℝ}
    (ht : ∀ a : EdgePotential X, (∀ x, ∑ i, exp (a i x) = 1) → P.expected a + b ≤ 0) :
    b ≤ P.entropy := by
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨a,ha,hh⟩ := P.code_close (by positivity : 0 < ε / 4)
  linarith [ht a ha]

end StationaryLaw

namespace VarDual
variable (D : VarDual T r d)

theorem expected (hr : ∀ i x, 0 < r i x) (a : EdgePotential X) :
    (D.law hr).expected a = D.Φ a := by
  rw [StationaryLaw.expected_edge,D.representation]
  refine sum_congr rfl fun i _ => ?_
  have he : (D.law hr).edge i = D.μ i := D.q_density _
  rw [he]

theorem lower (hr : ∀ i x, 0 < r i x) :
    d * (D.law hr).cost r ≤ (D.law hr).entropy := by
  refine (D.law hr).dual_entropy fun a ha => ?_
  rw [←StationaryLaw.expected_weight (D.law hr) hr,
    ←StationaryLaw.expected_add,D.expected hr]
  exact D.trial hr a (fun x => (ha x).le)

end VarDual

end
end Rigidity
