import Ramanujan
import BranchPattern

/-! Ramanujan sums in a single progression. Each pair of divisor
conditions has a CRT count with absolute error at most one. -/
namespace ShortSieve
open Finset
noncomputable section

def prog (X D a : ℕ) := (Ioc 0 X).filter (fun n => n ≡ a [MOD D])

theorem prog_eq (X D a : ℕ) :
    (prog X D a).card = (WeightedGap.ap 1 X D a).card := by
  have h : (prog X D a).card = ShiftGap.Branch.count X (fun n => n ≡ a [MOD D]) := by
    rw [prog,ShiftGap.Branch.count]
    congr 2
  rw [h,ShiftGap.Branch.count_eq,WeightedGap.ap]
  congr 2

theorem div_count (X a : ℕ) {D m : ℕ} (hd : 0 < D) (hm : 0 < m) (co : D.Coprime m) :
    |(((prog X D a).filter (fun n => m ∣ n)).card:ℝ) - X/((D:ℝ)*m)| ≤ 1 := by
  obtain ⟨z,hz,h0⟩ := Nat.chineseRemainder co a 0
  have eq : (prog X D a).filter (fun n => m ∣ n) = prog X (D*m) z := by
    ext n
    simp only [prog,mem_filter,Nat.modEq_and_modEq_iff_modEq_mul co |>.symm,
      ← Nat.modEq_zero_iff_dvd]
    exact ⟨fun h => ⟨h.1.1,h.1.2.trans hz.symm,h.2.trans h0.symm⟩,
      fun h => ⟨⟨h.1,h.2.1.trans hz⟩,h.2.2.trans h0⟩⟩
  have h := WeightedGap.apBounds 1 X (D*m) z (Nat.mul_pos hd hm)
  rw [eq,prog_eq,← Nat.cast_mul,abs_le]
  constructor <;> linarith

def term (d k n : ℕ) : ℝ := if k ∣ n then mu (d/k) * k else 0
def ram (d n : ℕ) := ∑ k ∈ d.divisors, term d k n

theorem ram_prime {d n : ℕ} (hd : 0 < d) (hn : n.Prime) (lt : d < n) :
    ram d n = mu d := by
  rw [ram,sum_eq_single_of_mem 1 (Nat.mem_divisors.mpr ⟨one_dvd _,hd.ne'⟩)]
  · simp [term]
  intro k hk ne
  have le := Nat.le_of_dvd hd (Nat.mem_divisors.mp hk).1
  exact ite_eq_right (fun dv => (ne_of_lt (le.trans_lt lt)) ((hn.dvd_iff_eq ne).mp dv).symm)

theorem pair_identity (X a D d e k l : ℕ) :
    ∑ n ∈ prog X D a, term d k n * term e l n =
    (((prog X D a).filter (fun n => Nat.lcm k l ∣ n)).card:ℝ) *
      (mu (d/k) * mu (e/l) * ((k:ℝ)*l)) := by
  let f := mu (d/k) * mu (e/l) * ((k:ℝ)*l)
  calc
    _ = ∑ n ∈ prog X D a, if Nat.lcm k l ∣ n then f else 0 := by
      apply sum_congr rfl
      intro n _
      simp only [term,Nat.lcm_dvd_iff,f]
      by_cases hk : k ∣ n <;> by_cases hl : l ∣ n <;> simp [hk,hl]; ring
    _ = _ := by rw [← sum_filter,sum_const,nsmul_eq_mul]

theorem pair_error (X a : ℕ) {D d e k l : ℕ} (hD : 0 < D)
    (co : D.Coprime d) (co' : D.Coprime e) (hk : k ∈ d.divisors) (hl : l ∈ e.divisors) :
    |(∑ n ∈ prog X D a, term d k n * term e l n) -
      (X/(D:ℝ)) * (mu (d/k) * mu (e/l) * (Nat.gcd k l:ℝ))| ≤ (d:ℝ)*e := by
  let m := Nat.lcm k l
  have hm : 0 < m := Nat.lcm_pos (Nat.pos_of_mem_divisors hk) (Nat.pos_of_mem_divisors hl)
  have ck := co.of_dvd_right (Nat.mem_divisors.mp hk).1
  have cl := co'.of_dvd_right (Nat.mem_divisors.mp hl).1
  have cm : D.Coprime m := (ck.mul_right cl).of_dvd_right (Nat.lcm_dvd_mul ..)
  have dc := div_count X a hD hm cm
  have eq : (X/(D:ℝ)) * (mu (d/k) * mu (e/l) * (Nat.gcd k l:ℝ)) =
      (X/((D:ℝ)*m)) * (mu (d/k) * mu (e/l) * ((k:ℝ)*l)) := by
    have h : (Nat.gcd k l:ℝ) * m = (k:ℝ)*l := by exact_mod_cast Nat.gcd_mul_lcm k l
    rw [← h]
    field_simp
  have kl : (k:ℝ) ≤ d := by
    exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.mem_divisors.mp hk).2) (Nat.mem_divisors.mp hk).1
  have ll : (l:ℝ) ≤ e := by
    exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.mem_divisors.mp hl).2) (Nat.mem_divisors.mp hl).1
  rw [pair_identity,eq,← sub_mul,abs_mul,abs_mul,abs_mul,abs_of_nonneg
    (show 0 ≤ (k:ℝ)*l by positivity)]
  calc
    _ ≤ 1 * (1 * 1 * ((d:ℝ)*e)) := mul_le_mul dc
      (mul_le_mul (mul_le_mul (abs_mu _) (abs_mu _) (abs_nonneg _) zero_le_one)
        (mul_le_mul kl ll (by positivity) (by positivity)) (by positivity) (by norm_num))
      (by positivity) zero_le_one
    _ = _ := by ring

theorem swap_three {A B C : Finset ℕ} (f : ℕ → ℕ → ℕ → ℝ) :
    ∑ n ∈ A, ∑ k ∈ B, ∑ l ∈ C, f n k l =
      ∑ k ∈ B, ∑ l ∈ C, ∑ n ∈ A, f n k l := by
  rw [sum_comm]
  exact sum_congr rfl (fun _ _ => sum_comm)

theorem correlation (X a : ℕ) {D d e : ℕ} (hD : 0 < D) (hd : 0 < d) (he : 0 < e)
    (co : D.Coprime d) (co' : D.Coprime e) :
    |(∑ n ∈ prog X D a, ram d n * ram e n) -
      (X/(D:ℝ)) * (if d = e then (d.totient:ℝ) else 0)| ≤ ((d:ℝ)*e)^2 := by
  rw [← orthogonal hd he]
  simp only [ram,sum_mul]
  simp only [mul_sum]
  rw [swap_three (fun n k l => term d k n * term e l n),← sum_sub_distrib]
  calc
    _ ≤ ∑ _k ∈ d.divisors, ∑ _l ∈ e.divisors, (d:ℝ)*e := by
      apply le_trans (abs_sum_le_sum_abs _ _)
      apply sum_le_sum
      intro k hk
      rw [← sum_sub_distrib]
      exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum
        (fun l hl => pair_error X a hD co co' hk hl))
    _ = (d.divisors.card:ℝ) * ((e.divisors.card:ℝ)*((d:ℝ)*e)) := by
      simp only [sum_const,nsmul_eq_mul]
    _ ≤ (d:ℝ)*(e*((d:ℝ)*e)) := by
      gcongr <;> exact Nat.card_divisors_le_self _
    _ = _ := by ring

end
end ShortSieve
