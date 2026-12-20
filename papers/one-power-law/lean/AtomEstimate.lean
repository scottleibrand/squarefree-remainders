import AtomHistogram

namespace LocalLaw
open Finset Filter Real Spread ShiftGap Representation
open scoped Classical Topology
noncomputable section
variable {B D N M W T X p q k r a b i n : ℕ} {z v ε δ η τ C : ℝ} {S J U V : Finset ℕ}
  {f g h : ℕ → ℝ} {A : ℕ → Finset ℕ}

/-! Each coarse bin above the comparison threshold has only a
limited chance to fall below the target. -/

def lossRatio (B D : ℕ) (z t : ℝ) :=
  (1 - expected B / expected D) * t / (t-z)

lemma cross_bound {t m : ℝ} (zn : 0 ≤ z) (gap : z < t) (old : t < v) (held : m ≤ v) :
    flag (m ≤ z) * ((t-z)*v) ≤ t*(v-m) := by
  by_cases sm : m ≤ z
  · rw [yes sm,one_mul]
    nlinarith only [mul_le_mul_of_nonneg_left sm (zn.trans gap.le),
      mul_le_mul_of_nonneg_left old.le zn]
  rw [no sm,zero_mul]
  exact mul_nonneg (zn.trans gap.le) (sub_nonneg.mpr held)

lemma estimate_fiber {t : ℝ} (le : D ≤ B) (zn : 0 ≤ z) (gap : z < t)
    (eq : M = ∏ q ∈ primes B \ primes D, q^2) (g : ℕ → ℕ)
    (coarse : ∀ i, g i ≡ a [MOD modulus D]) (right : ∀ i, g i ≡ i [MOD M]) :
    ∑ i ∈ range M, flag (below B z (g i)) ≤
      (M:ℝ) * (flag (below D t a) + (1-flag (below D t a)) * lossRatio B D z t) := by
  by_cases low : below D t a
  · rw [yes low,sub_self,zero_mul,add_zero,mul_one]
    exact (sum_le_sum fun _ _ => flag_le_one _).trans_eq (by simp)
  rw [no low,sub_zero,one_mul,zero_add]
  let T := (modulus B).totient
  let v := model D T 1 a
  have per : cycle B T := common_cycle B
  have old : t < v := by
    unfold below at low
    rw [independent (common_cycle D) (enlarge per le)] at low
    exact lt_of_not_ge low
  have vp := zn.trans_lt (gap.trans old)
  have gp := sub_pos.mpr gap
  have one (i) : flag (below B z (g i)) * ((t-z)*v) ≤ t*(v-model B T 1 (g i)) := by
    apply cross_bound zn gap old
    exact (monotone_model per (enlarge per le) le 1 (g i)).trans_eq
      (Representation.periodic (coarse i) T 1)
  apply le_of_mul_le_mul_right _ (mul_pos gp vp)
  rw [sum_mul]
  refine (sum_le_sum fun i _ => one i).trans_eq ?_
  rw [← mul_sum,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,
    lift_mean le eq g coarse right,lossRatio,split_expected le,
    mul_div_cancel_right₀ _ (expected_pos D).ne']
  unfold v
  field_simp

end
end LocalLaw
