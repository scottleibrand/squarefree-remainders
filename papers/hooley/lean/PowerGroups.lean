import LogPowers

/-! Group every Mangoldt-weighted divisor by its base prime. -/
open Finset ArithmeticFunction
noncomputable section
namespace PrimeLogs
open DivisorMean

theorem group_powers (n : ℕ) (g : ℕ → ℝ) :
    ∑ a ∈ n.divisors, Λ a * g a =
    ∑ p ∈ n.primeFactors, ∑ i ∈ range (n.factorization p),
      Real.log p * g (p^(i+1)) := by
  symm
  rw [sum_sigma']
  refine sum_bij_ne_zero (fun z _ _ => z.1 ^ (z.2+1)) ?_ ?_ ?_ ?_
  · rintro ⟨p,i⟩ hz _
    simp only [mem_sigma,Nat.mem_primeFactors,mem_range] at hz
    exact Nat.mem_divisors.mpr
      ⟨(hz.1.1.pow_dvd_iff_le_factorization hz.1.2.2).mpr hz.2,hz.1.2.2⟩
  · rintro ⟨p,i⟩ hp _ ⟨q,j⟩ hq _ eq
    have hp' := (Nat.mem_primeFactors.mp (mem_sigma.mp hp).1).1
    have hq' := (Nat.mem_primeFactors.mp (mem_sigma.mp hq).1).1
    obtain ⟨rfl,rfl⟩ := hp'.pow_inj hq' eq
    rfl
  · intro a ha hn
    have hpa := vonMangoldt_ne_zero_iff.mp (left_ne_zero_of_mul hn)
    obtain ⟨p,k,hp,hk,rfl⟩ := (isPrimePow_nat_iff a).mp hpa
    obtain _|i := k
    · omega
    obtain ⟨hpow,hn0⟩ := Nat.mem_divisors.mp ha
    have hpn : p ∣ n := dvd_trans (dvd_pow_self p hk.ne') hpow
    refine ⟨⟨p,i⟩,mem_sigma.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp,hpn,hn0⟩,
      mem_range.mpr ((hp.pow_dvd_iff_le_factorization hn0).mp hpow)⟩,?_,rfl⟩
    rw [vonMangoldt_apply_pow hk.ne',vonMangoldt_apply_prime hp] at hn
    exact hn
  · rintro ⟨p,i⟩ hz _
    have hp := (Nat.mem_primeFactors.mp (mem_sigma.mp hz).1).1
    simp only [vonMangoldt_apply_pow (Nat.succ_ne_zero i),vonMangoldt_apply_prime hp]

lemma group_log (n : ℕ) : Real.log n =
    ∑ p ∈ n.primeFactors, (n.factorization p:ℝ)*Real.log p := by
  simpa only [mul_one,vonMangoldt_sum,sum_const,card_range,nsmul_eq_mul]
    using group_powers n (fun _ => 1)

lemma T_mult : T.IsMultiplicative := by
  have hz : Z.IsMultiplicative := isMultiplicative_zeta.natCast
  exact (hz.mul hz).pmul (hz.mul hz)

lemma T_power {p : ℕ} (hp : p.Prime) (e : ℕ) : T (p^e) = ((e:ℝ)+1)^2 := by
  rw [T,pmul_apply,twice_prime hp,sq]

lemma T_split {n p : ℕ} (hp : p.Prime) (hn : n ≠ 0) {i : ℕ}
    (hi : i ≤ n.factorization p) :
    T (n / p^i) = ((↑(n.factorization p - i) : ℝ) + 1)^2 * T (n / p^n.factorization p) := by
  have hd := (hp.pow_dvd_iff_le_factorization hn).mpr (le_refl (n.factorization p))
  have e : n / p^i = p^(n.factorization p-i) * (n / p^n.factorization p) := by
    apply Nat.div_eq_of_eq_mul_left (pow_pos hp.pos i)
    rw [mul_right_comm, Nat.pow_sub_mul_pow p hi, Nat.mul_div_cancel' hd]
  rw [e,T_mult.map_mul_of_coprime ((Nat.coprime_ordCompl hp hn).pow_left _),T_power hp]

theorem T_top {n p : ℕ} (hp : p.Prime) (hn : n ≠ 0) :
    T n = ((n.factorization p:ℝ)+1)^2 * T (n / p^n.factorization p) := by
  simpa only [pow_zero,Nat.div_one,Nat.sub_zero] using T_split hp hn (Nat.zero_le _)

lemma sum_squares (e : ℕ) :
    ∑ i ∈ range e, ((i:ℝ)+1)^2 = (e:ℝ)*(e+1)*(2*e+1)/6 := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [sum_range_succ, ih]
    push_cast
    ring

theorem sum_T_power {n p : ℕ} (hp : p.Prime) (hn : n ≠ 0) :
    ∑ i ∈ range (n.factorization p), T (n / p^(i+1)) =
      (n.factorization p:ℝ)*(n.factorization p+1)*(2*n.factorization p+1)/6 *
      T (n / p^n.factorization p) := by
  rw [← sum_squares, ← sum_range_reflect (fun i => ((i:ℝ)+1)^2),Finset.sum_mul]
  refine sum_congr rfl (fun i hi => ?_)
  rw [T_split hp hn (mem_range.mp hi : i+1 ≤ n.factorization p),
    show n.factorization p - (i+1) = n.factorization p - 1 - i by omega]

#print axioms group_powers
#print axioms group_log
#print axioms sum_T_power

end PrimeLogs
