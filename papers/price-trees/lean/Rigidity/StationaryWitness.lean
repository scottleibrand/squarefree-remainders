import Rigidity.StationarySeparate
namespace Rigidity
open MeasureTheory Finset Real Filter
open scoped CompactlySupported Topology ENNReal Classical
noncomputable section
variable {X : Type} [MetricSpace X] [CompactSpace X]
  {T : Bool → C(X,X)} {r : Bool → C(X,ℝ)} {d : ℝ}


def varDrift (T : Bool → C(X,X)) (u : C(X,ℝ)) : EdgePotential X := fun i => u - u.comp (T i)

namespace VarDual
variable (D : VarDual T r d)

omit [CompactSpace X] in
theorem drift (hr : ∀ i x, 0 < r i x) (u : C(X,ℝ)) :
    D.Φ (varDrift T u) = 0 := by
  let a : EdgePotential X := varWeight hr d - log 2 • 1
  have he (t : ℝ) : D.Φ a + t * D.Φ (varDrift T u) ≤ 0 := by
    rw [←smul_eq_mul,←map_smul,←map_add]
    refine D.bound _ (t • u) (fun x => ?_)
    have hi (i : Bool) :
        (a + t • varDrift T u) i x - d * log (r i x) + (t • u) (T i x) - (t • u) x =
        -log 2 := by
      change (d * log (r i x) - log 2 * 1 + t * (u x - u (T i x))) - d * log (r i x) +
        t * u (T i x) - t * u x = _
      ring
    simp only [varTest,hi,Fintype.sum_bool,exp_neg,exp_log (by norm_num : (0:ℝ)<2)]
    norm_num
  by_contra hn
  have h := he ((1-D.Φ a)/D.Φ (varDrift T u))
  rw [div_mul_cancel₀ _ hn] at h
  linarith

omit [CompactSpace X] in
theorem trial (hr : ∀ i x, 0 < r i x) (a : EdgePotential X)
    (h : ∀ x, ∑ i, exp (a i x) ≤ 1) :
    D.Φ (a + varWeight hr d) ≤ 0 := by
  refine D.bound _ 0 (fun x => ?_)
  have he (i : Bool) : (a + varWeight hr d) i x - d * log (r i x) + (0 : C(X,ℝ)) (T i x) -
      (0 : C(X,ℝ)) x = a i x := by
    change (a i x + d * log (r i x)) - d * log (r i x) + 0 - 0 = _
    ring
  simp only [varTest,he]
  exact h x

def component (i : Bool) : C_c(X,ℝ) →ₚ[ℝ] ℝ where
  toFun f := D.Φ (Pi.single i f.toContinuousMap)
  map_add' f g := by
    change D.Φ (Pi.single i (f.toContinuousMap + g.toContinuousMap)) = _
    rw [Pi.single_add,map_add]
  map_smul' t f := by
    change D.Φ (Pi.single i (t • f.toContinuousMap)) = _
    rw [Pi.single_smul,map_smul]; rfl
  monotone' := by
    intro f g h
    have ht : Pi.single i f.toContinuousMap ≤ (Pi.single i g.toContinuousMap : EdgePotential X) :=
      Pi.single_le_single.mpr h
    have he := D.positive ((Pi.single i g.toContinuousMap : EdgePotential X) - (Pi.single i f.toContinuousMap : EdgePotential X))
      (fun j x => sub_nonneg.mpr (ht j x))
    rw [map_sub] at he
    exact sub_nonneg.mp he

variable [MeasurableSpace X] [BorelSpace X]

def μ (i : Bool) := RealRMK.rieszMeasure (D.component i)

instance finite (i : Bool) : IsFiniteMeasure (D.μ i) := by
  unfold μ
  infer_instance

theorem representation (a : EdgePotential X) :
    D.Φ a = ∑ i, ∫ x, a i x ∂D.μ i := by
  have he (i) : (∫ x, a i x ∂D.μ i) = D.Φ (Pi.single i (a i)) :=
    RealRMK.integral_rieszMeasure (D.component i) ⟨a i,HasCompactSupport.of_compactSpace _⟩
  have ha : a = ∑ i, (Pi.single i (a i) : EdgePotential X) := by
    funext i
    cases i <;> simp [Pi.single_apply]
  simp only [he,←map_sum]
  exact congrArg D.Φ ha

end VarDual

end
end Rigidity
