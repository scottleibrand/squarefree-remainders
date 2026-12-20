import AtomEstimate

namespace LocalLaw
open Finset Filter Real Spread ShiftGap Representation
open scoped Classical Topology
noncomputable section
variable {B D N M W T X p q k r a b i n : ℕ} {z v ε δ η τ C : ℝ} {S J U V : Finset ℕ}
  {f g h : ℕ → ℝ} {A : ℕ → Finset ℕ}

variable {t : ℝ}

theorem finite_bracket (le : D ≤ B) (zn : 0 ≤ z) (gap : z < t) :
    histogram B z ≤ histogram D t + (1/2 - histogram D t) * lossRatio B D z t := by
  let M := ∏ q ∈ primes B \ primes D, q^2
  have mp : 0 < M := prod_pos fun _ h => pow_pos (prime_mem.mp (mem_sdiff.mp h).1).1.1.pos _
  have co : M.Coprime (modulus D) := (Nat.Coprime.of_dvd_left (dvd_mul_left _ 2) (diff_coprime D B)).symm
  have sub : primes D ⊆ primes B := fun _ h =>
    prime_mem.mpr ⟨(prime_mem.mp h).1,(prime_mem.mp h).2.trans le⟩
  have eq : modulus B = M*modulus D := (prod_sdiff sub).symm
  have lp := modulus_pos D
  rw [hist_eq,hist_eq,circle,circle,eq,crt_range mp lp co]
  have h (a : ℕ) := estimate_fiber le zn gap rfl
    (fun i => (Nat.chineseRemainder co i a).val) (a:=a)
    (fun i => (Nat.chineseRemainder co i a).property.2)
    (fun i => (Nat.chineseRemainder co i a).property.1)
  refine (div_le_div_of_nonneg_right
    (div_le_div_of_nonneg_right (sum_le_sum fun a _ => h a) (by positivity))
      (by norm_num)).trans_eq ?_
  rw [← mul_sum,sum_add_distrib,← sum_mul,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,
    mul_one,Nat.cast_mul]
  field_simp
  ring

theorem bracket (D : ℕ) (zn : 0 ≤ z) (gap : z < t) :
    law z ≤ estimate D z t := by
  have a : Tendsto (fun B => lossRatio B D z t) atTop
      (𝓝 ((1 - (8/π^2)/expected D) * t / (t-z))) :=
    ((tendsto_const_nhds.sub (expected_limit.div_const _)).mul_const _).div_const _
  have b := (tendsto_const_nhds (x:=histogram D t)).add
    (a.const_mul (1/2 - histogram D t))
  rw [estimate,keep_eq,mul_assoc (1/2 - _),mul_div_assoc]
  apply le_of_tendsto_of_tendsto (hist_limit z) b
  filter_upwards [eventually_ge_atTop D] with B le
  exact finite_bracket le zn gap

lemma hist_top (D : ℕ) (big : 1 ≤ z) : histogram D z = 1/2 := by
  have yes' (i : ℕ) : below D z i := (model_range (common_cycle D).1 D 1 i).2.trans big
  have mp := modulus_pos D
  rw [hist_eq,circle]
  simp only [yes (yes' _),sum_const,card_range,nsmul_eq_mul,mul_one,div_self
    (by positivity : (modulus D:ℝ) ≠ 0)]

lemma hist_neg (D : ℕ) (neg : z < 0) : histogram D z = 0 := by
  have out (i) : ¬ below D z i := not_le.mpr (neg.trans_le (model_range (common_cycle D).1 D 1 i).1)
  rw [hist_eq,circle]
  simp [no (out _)]

lemma law_top (big : 1 ≤ z) : law z = 1/2 :=
  tendsto_nhds_unique (hist_limit z) (Tendsto.congr (fun B => (hist_top B big).symm)
    tendsto_const_nhds)

lemma law_neg (neg : z < 0) : law z = 0 :=
  tendsto_nhds_unique (hist_limit z) (Tendsto.congr (fun B => (hist_neg B neg).symm)
    tendsto_const_nhds)

end
end LocalLaw
