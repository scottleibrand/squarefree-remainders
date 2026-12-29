import Rigidity.PressTangent

/-! Pointwise pressure domination does not require cube generation or
separation. Those assumptions enter the distinct rank-integration argument. -/
namespace Rigidity
open Finset Module Real
open scoped Classical
noncomputable section
variable {k r : ℕ} {b : ℝ} {F : EntropyFlag k r}

variable {L : SplitRows k} {V : RowSpace k} {n : Fin k} {p : Prices k}
  {μ : BitColumn k → ℝ} {C : PressCuts p}

theorem pressBalance_static (hc : canonicalRows L) (u : Fin k)
    (hμ : μ ∈ probVectors (BitColumn k)) (hs : ∀ x, μ x ≠ 0 → liftBits x ∈ V)
    (hp : p ∈ conePrices L) (C : PressCuts p) :
    C.bill L V μ = ∑ i, C.actual L V μ i := by
  have hu : pressBelow L 0 u = univ := by ext; simp [pressBelow]
  have h (j) : pressAccount L V μ (C.mask j) =
      ∑ i, (pressDelta L V μ (C.mask j) i - pressMI L V μ (C.mask j) i) := by
    have e := pressDelta_balance L V μ (C.mask j) hc hμ.2 hs 0 u
    rw [hu,sum_sub_distrib,inter_univ] at e
    exact (sub_eq_iff_eq_add.mp e).symm
  simp_rw [PressCuts.bill,h,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => pressFork_weighted L V μ i C hp

theorem pressStatic_optimum (hc : canonicalRows L) (hv : V ≤ rowSpace L n.val)
    (hμ : μ ∈ probVectors (BitColumn k)) (hs : ∀ x, μ x ≠ 0 → liftBits x ∈ V)
    (hp : p ∈ conePrices L) (hpos : ∀ i, 0 < p i) (O : PressOpt L n.val C) :
    C.bill L V μ ≤ splitPressure L n.val p := by
  have hu : pressPiece L univ := pressPiece_univ L n
  have hm : μ ∈ splitLaws L n.val :=
    ⟨hμ,fun x hx => by_contra fun e => hx (hv (hs x e))⟩
  rw [pressBalance_static hc n hμ hs hp]
  by_cases hd : pressMissing L V univ
  · have e := O.induction (V := V) ⟨hc,hv⟩ hp hpos hm hs (pressLocalUpper_proved k)
      univ hu 0 ⟨le_rfl, fun i _ => by rw [mul_zero]; exact hp.1.1 i⟩
    rw [PressOpt.bound,ite_eq_left hd] at e
    have g := e 0 le_rfl (by norm_num)
    simp only [PressOpt.deficit,PressOpt.P,PressCuts.objective,pressReward,mul_zero,zero_mul,
      add_zero,sub_zero,pressScore_univ] at g
    exact (sub_nonneg.mp g).trans (pressBase_le L C (O.legal univ 0))
  rw [pressFull_actual hc hu hd hμ hs hp,pressScore_univ]
  exact pressBase_le L C hm

end
end Rigidity
