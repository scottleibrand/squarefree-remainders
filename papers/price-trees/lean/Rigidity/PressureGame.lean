import Rigidity.PressureAnalysis
import Mathlib.Topology.Sion

namespace Rigidity
open Finset
open scoped Classical
noncomputable section
variable {k : ℕ}

theorem cone_positive (L : SplitRows k) (hk : 2 ≤ k) : ∃ p ∈ conePrices L, ∀ i, 0 < p i := by
  let f (i : Slot k) := (2 : ℝ)^i.val
  have hp (i) : 0 < f i := by unfold f; positivity
  have ht : 0 < ∑ i, f i :=
    sum_pos (fun i _ => hp i) ⟨⟨0,by omega⟩,mem_univ _⟩
  let t := (∑ i, f i)⁻¹
  have h : 0 < t := inv_pos.mpr ht
  refine ⟨fun i => f i * t,⟨⟨fun i => (mul_pos (hp i) h).le,?_⟩,?_⟩,fun i => mul_pos (hp i) h⟩
  · exact (sum_mul _ _ _).symm.trans (mul_inv_cancel₀ ht.ne')
  intro i j hij
  change 7/5 * (f i * t) ≤ f j * t
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ h.le
  have e := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
    (show i.val + 1 ≤ j.val from hij.1)
  rw [pow_succ] at e
  exact le_trans (by unfold f; nlinarith [hp i, show (0:ℝ) < 2^i.val by positivity]) e

theorem probVectors_convex (ι : Type) [Fintype ι] : Convex ℝ (probVectors ι) := by
  intro p hp q hq a b ha hb h
  exact ⟨fun i => add_nonneg (mul_nonneg ha (hp.1 i)) (mul_nonneg hb (hq.1 i)),
    by simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,sum_add_distrib,← mul_sum,
        hp.2,hq.2,mul_one,h]⟩

theorem cone_compact (L : SplitRows k) : IsCompact (conePrices L) := by
  have e : conePrices L = probVectors (Slot k) ∩
      ⋂ i, ⋂ j, ⋂ (_ : splitAncestor L i j), {p : Prices k | (7/5:ℝ)*p i ≤ p j} := by
    ext; simp [conePrices]
  rw [e]
  exact (probVectors_compact _).inter_right (isClosed_iInter fun _ =>
    isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_le (by fun_prop) (by fun_prop))

theorem cone_convex (L : SplitRows k) : Convex ℝ (conePrices L) := by
  intro p hp q hq a b ha hb h
  refine ⟨probVectors_convex _ hp.1 hq.1 ha hb h,fun i j hij => ?_⟩
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  linarith [mul_le_mul_of_nonneg_left (hp.2 i j hij) ha,
    mul_le_mul_of_nonneg_left (hq.2 i j hij) hb]

theorem program_net_iff (L : SplitRows k) (w : Fin k → ℝ) (b : ℝ)
    (p : Prices k) (hp : p ∈ conePrices L) :
    (∑ v, p v * splitTime w b v ≤ ∑ i, w i * splitPressure L i.val p) ↔
    b ≤ ∑ i, w i * netPressure L i.val p := by
  simp only [splitTime,netPressure,mul_add,mul_sub,sum_add_distrib,sum_sub_distrib,
    ← sum_mul,hp.1.2,one_mul]
  rw [le_sub_iff_add_le]
  have e : ∑ v, p v * (∑ i : Fin k, if v.val < i.val then w i else 0) =
      ∑ i, w i * ∑ v, if v.val < i.val then p v else 0 := by
    simp only [mul_sum,mul_ite,mul_zero]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun v _ => by rw [mul_comm]
  rw [e]

theorem splitProgram_net {L : SplitRows k} {w : Fin k → ℝ} {b : ℝ} (h : splitProgram L w b)
    (p : Prices k) (hp : p ∈ conePrices L) : b ≤ ∑ i, w i * netPressure L i.val p :=
  (program_net_iff L w b p hp).mp (h.2.2.2.2 p hp)

end
end Rigidity
