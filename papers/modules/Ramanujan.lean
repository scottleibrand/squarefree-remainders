import Mathlib.NumberTheory.SelbergSieve
import GapBase

/-! An elementary upper-bound sieve for prime arguments, using the
divisor-sum form of Ramanujan sums. This file proves orthogonality. -/
namespace ShortSieve
open Finset ArithmeticFunction
noncomputable section

def mu (d : ℕ) : ℝ := (moebius d : ℝ)

theorem abs_mu (d : ℕ) : |mu d| ≤ 1 := by
  unfold mu
  exact_mod_cast (abs_moebius_le_one (n:=d))

theorem sq_mu {d : ℕ} (hd : Squarefree d) : mu d ^ 2 = 1 := by
  unfold mu
  have h : moebius d ^ 2 = 1 := by rw [moebius_sq,ite_eq_left hd]
  exact_mod_cast h

theorem mu_sum (d : ℕ) : ∑ k ∈ d.divisors, mu k = if d = 1 then 1 else 0 := by
  have h : ∑ k ∈ d.divisors, moebius k = if d = 1 then 1 else 0 := by
    rw [← coe_mul_zeta_apply,moebius_mul_coe_zeta,one_apply]
  unfold mu
  rw [← Int.cast_sum,h]
  split <;> simp

/-- One triangular identity for the Möbius transform on divisors. -/
theorem mu_diag {d : ℕ} (hd : 0 < d) (j : ℕ) :
    ∑ k ∈ d.divisors, (if j ∣ k then mu (d/k) else 0) = if j = d then 1 else 0 := by
  by_cases dj : j ∣ d
  · have j0 := Nat.pos_of_dvd_of_pos dj hd
    have eq : (∑ k ∈ d.divisors, if j ∣ k then mu (d/k) else 0) =
        ∑ k ∈ d.divisors, if k ∣ d/j then mu k else 0 := by
      rw [← Nat.sum_div_divisors d (fun k => if j ∣ k then mu (d/k) else 0)]
      apply sum_congr rfl
      intro k hk
      have kd := (Nat.mem_divisors.mp hk).1
      have iff : j ∣ d/k ↔ k ∣ d/j := by
        rw [Nat.dvd_div_iff_mul_dvd kd,Nat.dvd_div_iff_mul_dvd dj,Nat.mul_comm]
      simp only [Nat.div_div_self kd hd.ne',iff]
    rw [eq,← sum_filter,Nat.divisors_filter_dvd_of_dvd hd.ne' (Nat.div_dvd_of_dvd dj),mu_sum]
    have iff : d/j = 1 ↔ j = d := by
      constructor
      · intro h
        have m := Nat.mul_div_cancel' dj
        rwa [h,Nat.mul_one] at m
      rintro rfl
      exact Nat.div_self j0
    simp only [iff]
  have ne : j ≠ d := by rintro rfl;exact dj (dvd_refl _)
  rw [ite_eq_right ne]
  apply sum_eq_zero
  intro k hk
  exact ite_eq_right (fun h => dj (dvd_trans h (Nat.mem_divisors.mp hk).1))

theorem gcd_sum {l : ℕ} (hl : 0 < l) (k : ℕ) :
    (Nat.gcd k l:ℝ) =
      ∑ j ∈ l.divisors, if j ∣ k then (j.totient:ℝ) else 0 := by
  have eq : l.divisors.filter (fun j => j ∣ k) = (Nat.gcd k l).divisors := by
    ext j
    have gp := Nat.gcd_pos_of_pos_right k hl
    simp only [mem_filter,Nat.mem_divisors,Nat.dvd_gcd_iff]
    exact ⟨fun h => ⟨⟨h.2,h.1.1⟩,gp.ne'⟩,fun h => ⟨⟨h.1.2,hl.ne'⟩,h.1.1⟩⟩
  rw [← sum_filter,eq,← Nat.cast_sum,Nat.sum_totient]

theorem gcd_diag {d l : ℕ} (hd : 0 < d) (hl : 0 < l) :
    ∑ k ∈ d.divisors, mu (d/k) * (Nat.gcd k l:ℝ) =
      if d ∣ l then (d.totient:ℝ) else 0 := by
  calc
    _ = ∑ j ∈ l.divisors, (j.totient:ℝ) *
        ∑ k ∈ d.divisors, (if j ∣ k then mu (d/k) else 0) := by
      simp only [gcd_sum hl,mul_sum,mul_ite,mul_zero]
      rw [sum_comm (s:=l.divisors)]
      apply sum_congr rfl
      intro k _
      apply sum_congr rfl
      intro j _
      rw [mul_comm]
    _ = _ := by
      have iff : d ∈ l.divisors ↔ d ∣ l :=
        Nat.mem_divisors.trans (and_iff_left hl.ne')
      simp only [mu_diag hd,mul_ite,mul_one,mul_zero,sum_ite_eq',iff]

/-- Mean product of two Ramanujan sums. -/
theorem orthogonal {d e : ℕ} (hd : 0 < d) (he : 0 < e) :
    ∑ k ∈ d.divisors, ∑ l ∈ e.divisors,
      mu (d/k) * mu (e/l) * (Nat.gcd k l:ℝ) =
    if d = e then (d.totient:ℝ) else 0 := by
  rw [sum_comm]
  calc
    _ = (d.totient:ℝ) * ∑ l ∈ e.divisors, (if d ∣ l then mu (e/l) else 0) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro l hl
      calc
        _ = mu (e/l) * ∑ k ∈ d.divisors, mu (d/k) * (Nat.gcd k l:ℝ) := by
          rw [mul_sum]
          apply sum_congr rfl
          intros
          ring
        _ = _ := by
          rw [gcd_diag hd (Nat.pos_of_mem_divisors hl)]
          split <;> ring
    _ = _ := by rw [mu_diag he];split <;> ring

end
end ShortSieve
