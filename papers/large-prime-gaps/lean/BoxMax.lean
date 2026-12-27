import BoxDigit

namespace Protected
open Finset Real
noncomputable section

theorem shell (f : ℕ → ℝ) (n : ℕ) :
    ∑ a ∈ range n, ∑ c ∈ range n, f (max a c) =
       ∑ k ∈ range n, (2*(k:ℝ)+1) * f k := by
  induction n with
  | zero => simp
  | succ n ih =>
    have A : ∑ i ∈ range n, f (max i n) = n * f n := by
      rw [sum_congr rfl (fun i h => congrArg f (max_eq_right (mem_range.mp h).le))]
      simp
    have B : ∑ i ∈ range n, f (max n i) = n * f n := by
      simp_rw [max_comm n]
      exact A
    rw [sum_range_succ, sum_range_succ (fun k => (2*(k:ℝ)+1)*f k)]
    simp_rw [sum_range_succ]
    rw [sum_add_distrib,ih,A,B,max_self]
    ring

def shellBound (r : ℝ) (k : ℕ) := if k = 0 then 1 else 2*r^k

lemma geom_shell (r : ℝ) (n : ℕ) :
    (1-r)^2 * (∑ k ∈ range n, (2*(k:ℝ)+1) * r^k) =
      (1+r) - r^n * (2*n*(1-r)+(1+r)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,mul_add,ih,pow_succ,Nat.cast_succ]
    ring

lemma mass_shell {r : ℝ} (hr : 0 < r) (hr' : r < 1) (n : ℕ) :
    (∑ a ∈ range n, ∑ c ∈ range n, shellBound r (max a c)) ≤ (1-r)⁻¹^6 := by
  rw [shell]
  have pos : 0 < 1-r := sub_pos.mpr hr'
  rcases n with _|n
  · simp only [range_zero,sum_empty]
    positivity
  have eq : (∑ k ∈ range (n+1), (2*(k:ℝ)+1) * shellBound r k) =
      2 * (∑ k ∈ range (n+1), (2*(k:ℝ)+1) * r^k) - 1 := by
    rw [sum_range_succ',sum_range_succ' (fun k => (2*(k:ℝ)+1)*r^k),mul_add,mul_sum]
    simp only [shellBound,Nat.succ_ne_zero,↓reduceIte,pow_zero,Nat.cast_zero]
    simp_rw [mul_left_comm (2:ℝ)]
    ring
  rw [eq]
  apply le_of_mul_le_mul_left _ (pow_pos pos 2)
  have geo := geom_shell r (n+1)
  have r1 : 1+r ≤ (1-r)⁻¹ := by
    rw [← one_div,le_div_iff₀ pos]
    nlinarith
  have r4 : 1+4*r ≤ (1-r)⁻¹^4 := by
    calc
      _ ≤ (1+r)^4 := by nlinarith [pow_pos hr 3,pow_pos hr 4]
      _ ≤ _ := pow_le_pow_left₀ (by positivity) r1 4
  rw [show (1-r)^2 * ((1-r)⁻¹^6) = (1-r)⁻¹^4 by field_simp]
  have z : 0 ≤ r^(n+1) * (2*((n+1:ℕ):ℝ)*(1-r)+(1+r)) := by positivity
  linarith [sq_nonneg r]

#print axioms mass_shell
end
end Protected
