import AtomDigits
import AtomBinsQuestion

namespace LocalLaw
open Finset Filter Real Spread ShiftGap Representation
open scoped Classical Topology
noncomputable section
variable {B D N M W T X p q k r a b i n : ℕ} {z v ε δ η τ C : ℝ} {S J U V : Finset ℕ}
  {f g h : ℕ → ℝ} {A : ℕ → Finset ℕ}

lemma keep_lower (D : ℕ) : 8/π^2 ≤ expected D := by
  apply le_of_tendsto expected_limit
  filter_upwards [eventually_ge_atTop D] with B le
  rw [split_expected le]
  apply mul_le_of_le_one_left (expected_pos D).le
  unfold factor
  apply prod_le_one₀
  · intro p hp
    have hi : 1 < (p:ℝ) := by
      exact_mod_cast (prime_mem.mp (mem_sdiff.mp hp).1).1.1.one_lt
    rw [sub_nonneg,div_le_one (by positivity)]
    exact (one_lt_pow₀ hi (by decide)).le
  exact fun _ _ => sub_le_self _ (by positivity)

lemma bin_fiber (le : D ≤ B) (zn : 0 ≤ z)
    (eq : M = ∏ q ∈ primes B \ primes D, q^2) (g : ℕ → ℕ)
    (coarse : ∀ i, g i ≡ a [MOD modulus D]) (right : ∀ i, g i ≡ i [MOD M]) :
    ∑ i ∈ range M, flag (below B z (g i)) ≤
      (M:ℝ) * binCost D z (model D (modulus D).totient 1 a) := by
  have all : ∑ i ∈ range M, flag (below B z (g i)) ≤ (M:ℝ) :=
    (sum_le_sum fun _ _ => flag_le_one _).trans_eq (by simp)
  let T := (modulus B).totient
  let v := model D T 1 a
  have per : cycle B T := common_cycle B
  rw [independent (common_cycle D) (enlarge per le),binCost,keep_eq]
  split
  next => rwa [mul_one]
  next high =>
    have big : z < v := lt_of_not_ge high
    have vp := zn.trans_lt big
    have gap := sub_pos.mpr big
    rw [mul_min_of_nonneg _ _ (Nat.cast_nonneg M),mul_one]
    apply le_min all
    rw [← mul_div_assoc,le_div_iff₀ gap,sum_mul]
    have one (i) : flag (below B z (g i)) * (v-z) ≤ v-model B T 1 (g i) := by
      by_cases h : below B z (g i)
      · rw [yes h,one_mul];exact sub_le_sub_left h _
      rw [no h,zero_mul]
      exact sub_nonneg.mpr ((monotone_model per (enlarge per le) le 1 (g i)).trans_eq
        (Representation.periodic (coarse i) T 1))
    refine (sum_le_sum fun i _ => one i).trans ?_
    rw [sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,lift_mean le eq g coarse right]
    have f : (8/π^2) / expected D ≤ factor (primes B \ primes D) :=
      (div_le_iff₀ (expected_pos D)).mpr ((keep_lower B).trans_eq (split_expected le))
    have h := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right f vp.le)
      (Nat.cast_nonneg (α:=ℝ) M)
    unfold v at h ⊢
    linarith only [h]

end
end LocalLaw
