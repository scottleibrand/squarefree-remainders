import PowerGroups

/-! The leading coefficients cancel but the pointwise discrepancy is positive
on every repeated prime. A single estimate thus pays for all repetitions. -/
open Finset ArithmeticFunction
noncomputable section
namespace PrimeLogs
open DivisorMean

def head (n p : ℕ) : ℝ := Real.log p * T n

def mass (n p : ℕ) : ℝ :=
  4 * (Real.log p * ∑ i ∈ range (n.factorization p), T (n / p^(i+1)))

def gap (n p : ℕ) : ℝ := mass n p - n.factorization p * head n p

theorem excess_sum (n : ℕ) : excess n = ∑ p ∈ n.primeFactors, gap n p := by
  have h : (Λ*T) n = ∑ p ∈ n.primeFactors,
      ∑ i ∈ range (n.factorization p), Real.log p * T (n / p^(i+1)) := by
    rw [mul_apply, Nat.sum_divisorsAntidiagonal (fun a b => Λ a * T b)]
    exact group_powers n (fun a => T (n/a))
  rw [excess_apply,h,group_log,Finset.mul_sum,Finset.sum_mul,← sum_sub_distrib]
  refine sum_congr rfl fun p _ => ?_
  rw [gap,mass,head, ← Finset.mul_sum,mul_assoc]

lemma head_nn (n p : ℕ) : 0 ≤ head n p :=
  mul_nonneg (Real.log_natCast_nonneg _) (T_nn _)

theorem gap_formula {n p : ℕ} (hp : p.Prime) (hn : n ≠ 0) :
    gap n p = ((n.factorization p:ℝ)*(n.factorization p-1)*(n.factorization p+1)/3) *
      (Real.log p * T (n / p^n.factorization p)) := by
  rw [gap,mass,head,T_top hp hn,sum_T_power hp hn]
  ring

lemma exp_pos {n p : ℕ} (h : p ∈ n.primeFactors) : 1 ≤ n.factorization p := by
  obtain ⟨hp,hp',hn⟩ := Nat.mem_primeFactors.mp h
  exact (hp.pow_dvd_iff_le_factorization hn).mp (by simpa using hp')

lemma gap_nn {n p : ℕ} (h : p ∈ n.primeFactors) : 0 ≤ gap n p := by
  have he : (1:ℝ) ≤ n.factorization p := by exact_mod_cast exp_pos h
  have := sub_nonneg.mpr he
  obtain ⟨hp,_,hn⟩ := Nat.mem_primeFactors.mp h
  rw [gap_formula hp hn]
  exact mul_nonneg (by positivity) (mul_nonneg (Real.log_natCast_nonneg _) (T_nn _))

theorem excess_nn : NN excess := by
  intro n
  rw [excess_sum]
  exact sum_nonneg fun _ => gap_nn

lemma repeated_charge {n p : ℕ} (h : p ∈ n.primeFactors) (he : 2 ≤ n.factorization p) :
    (n.factorization p:ℝ) * head n p ≤ 9 * gap n p := by
  obtain ⟨hp,_,hn⟩ := Nat.mem_primeFactors.mp h
  have he' : (2:ℝ) ≤ n.factorization p := by exact_mod_cast he
  have ht := T_nn (n / p^n.factorization p)
  have hlog := Real.log_natCast_nonneg p
  rw [gap_formula hp hn,head,T_top hp hn]
  have h0 := mul_nonneg (sub_nonneg.mpr he') (show 0 ≤ (n.factorization p:ℝ) *
      (n.factorization p + 1) * (Real.log p * T (n / p^n.factorization p)) by positivity)
  linarith only [h0]

theorem repeated_bound {n p : ℕ} (h : p ∈ n.primeFactors) (he : 2 ≤ n.factorization p) :
    mass n p + head n p ≤ 19 * gap n p := by
  have he' : (1:ℝ) ≤ n.factorization p := by exact_mod_cast exp_pos h
  have hh := le_mul_of_one_le_left (head_nn n p) he'
  have b := repeated_charge h he
  unfold gap at *
  linarith

#print axioms excess_sum
#print axioms excess_nn
#print axioms repeated_charge
#print axioms repeated_bound

end PrimeLogs
