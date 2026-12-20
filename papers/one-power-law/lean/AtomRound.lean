import AtomBins
import AtomRoundQuestion
import Mathlib.Analysis.Real.Pi.Bounds

namespace LocalLaw
open Finset Filter Real Spread ShiftGap Representation
open scoped Classical Topology
noncomputable section
variable {B D N M W T X p q k r a b i n : ℕ} {z v ε δ η τ C : ℝ} {S J U V : Finset ℕ}
  {f g h : ℕ → ℝ} {A : ℕ → Finset ℕ}

lemma rounded_safe (D Q : ℕ) (qp : 0 < Q) (zn : 0 ≤ z) (v : ℝ) :
    binCost D z v ≤ roundedCost D Q z v := by
  rw [binCost,roundedCost]
  split
  next => exact le_rfl
  next high =>
    have pos := lt_of_not_ge high
    have vp := zn.trans_lt pos
    have eps : 8/(3.14159265358979323847:ℝ)^2 ≤ 8/π^2 :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (pow_le_pow_left₀ Real.pi_pos.le Real.pi_lt_d20.le _)
    have kp : 0 < sieveKeep D := by rw [keep_eq];exact expected_pos D
    apply min_le_min le_rfl
    rw [le_div_iff₀ (by positivity),mul_comm]
    apply le_trans _ (Nat.le_ceil _)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply div_le_div_of_nonneg_right _ (sub_nonneg.mpr pos.le)
    apply mul_le_mul_of_nonneg_right _ vp.le
    exact sub_le_sub_left (div_le_div_of_nonneg_right eps kp.le) _

theorem rounded_answer : roundedClaim := by
  intro D Q qp z zn
  refine ⟨hist_below D z,(bin_answer D z zn).2.trans ?_⟩
  unfold binUpper roundedUpper
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact sum_le_sum fun _ _ => rounded_safe D Q qp zn _

theorem checked_distribution :
    (lawClaim ∧ leftClaim ∧ noPositiveClaim ∧ allClaim) ∧ graphClaim ∧ binClaim ∧ roundedClaim :=
  ⟨full_result,graph_answer,bin_answer,rounded_answer⟩

end
end LocalLaw
