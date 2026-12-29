import Higher

open Filter Topology Finset ArithmeticFunction

noncomputable section
namespace DivisorMean

def lc : ℝ := Real.log 4 + 4
theorem lc0 : 0 ≤ lc := add_nonneg (Real.log_nonneg (by norm_num)) (by norm_num)

lemma psi_bound {x : ℝ} (hx : 0 ≤ x) :
    (∑ n ∈ Icc 1 ⌊x⌋₊, vonMangoldt n) ≤ lc * x := by
  rw [show Icc 1 ⌊x⌋₊ = Ioc 0 ⌊x⌋₊ by ext; simp; omega]
  exact Chebyshev.psi_le_const_mul_self hx

lemma log_sum_squeeze {n : ℕ} (hn : 1 ≤ n) :
    n*Real.log n - n ≤ ∑ i ∈ Icc 1 n, Real.log i ∧
    (∑ i ∈ Icc 1 n, Real.log i) ≤ n*Real.log n := by
  constructor
  · have mon : MonotoneOn Real.log (Set.Icc (↑(1:ℕ)) (n:ℝ)) :=
      fun a ha b _ le => Real.log_le_log (by have := ha.1; norm_num at this; linarith) le
    have h := MonotoneOn.integral_le_sum_Ico hn mon
    rw [integral_log,Nat.cast_one, Real.log_one,mul_zero,sub_zero,
      sum_Ico_add' (fun i : ℕ => Real.log i) 1 n 1] at h
    have eq : Icc 1 n = Ico 1 (n+1) := by ext; simp
    rw [eq,← sum_Ico_consecutive (f := fun a : ℕ => Real.log a) (n := 1+1)
      (by decide) (by omega)]
    rw [show (∑ a ∈ Ico (1:ℕ) (1+1), Real.log a) = 0 by simp]
    linarith
  · have h := sum_le_sum (s := Icc 1 n) (f := fun i : ℕ => Real.log i)
      (g := fun _ => Real.log n) (fun i hi => Real.log_le_log
        (by have := (mem_Icc.mp hi).1; positivity) (by exact_mod_cast (mem_Icc.mp hi).2))
    simpa [Nat.card_Icc] using h

def mang (n : ℕ) := ∑ i ∈ Icc 1 n, vonMangoldt i / i

lemma mang_bound {n : ℕ} (hn : 1 ≤ n) :
    Real.log n - 1 ≤ mang n ∧ mang n ≤ Real.log n + lc := by
  have hp : (0:ℝ) < n := by positivity
  have hl := summ_mul vonMangoldt Z hp.le
  rw [show vonMangoldt*Z = ArithmeticFunction.log from vonMangoldt_mul_zeta,
    summ, Nat.floor_natCast] at hl
  simp_rw [log_apply,summ_z] at hl
  have h := log_sum_squeeze hn
  have psi := psi_bound hp.le
  rw [Nat.floor_natCast] at psi
  constructor <;> apply (mul_le_mul_iff_left₀ hp).mp
  all_goals unfold mang; rw [sum_mul]
  · rw [sub_mul,one_mul,mul_comm]
    refine h.1.trans ?_
    rw [hl]
    refine sum_le_sum fun i _ => ?_
    rw [div_mul_eq_mul_div, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity)) vonMangoldt_nonneg
  · have hm := add_le_add h.2 psi
    rw [hl,← sum_add_distrib] at hm
    rw [add_mul,mul_comm (Real.log _)]
    refine le_trans (sum_le_sum ?_) hm
    intro i _
    rw [div_mul_eq_mul_div, mul_div_assoc]
    simpa [mul_add] using mul_le_mul_of_nonneg_left
      (Nat.lt_floor_add_one ((n:ℝ)/i)).le (vonMangoldt_nonneg (n := i))

def ps (x : ℝ) := (Icc 1 ⌊x⌋₊).filter Nat.Prime
def first (x : ℝ) := ∑ p ∈ ps x, Real.log p / p

theorem prime_diff (x : ℝ) : first x ≤ mang ⌊x⌋₊ ∧ mang ⌊x⌋₊ ≤ first x + excess := by
  classical
  have id : first x = ∑ n ∈ ps x, vonMangoldt n / n := by
    apply sum_congr rfl
    intro n hn
    rw [vonMangoldt_apply_prime (mem_filter.mp hn).2]
  rw [id,ps,mang,← sum_filter_add_sum_filter_not (Icc 1 ⌊x⌋₊) Nat.Prime]
  constructor
  · exact le_add_of_nonneg_right (sum_nonneg fun n _ => div_nonneg vonMangoldt_nonneg
      (Nat.cast_nonneg _))
  apply add_le_add le_rfl
  rw [← sum_filter_of_ne (p := IsPrimePow)]
  · refine high_sum (fun n hn => ?_) ?_
    · exact ⟨(mem_filter.mp hn).2,(mem_filter.mp (mem_filter.mp hn).1).2⟩
    intro p k hp hk
    have h1 : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
    have h0 : 1 ≤ (↑(p^k):ℝ) := by exact_mod_cast Nat.one_le_pow k _ hp.pos
    exact div_le_div_of_nonneg_right
      (vonMangoldt_le_log.trans (le_mul_of_one_le_left (Real.log_nonneg h0)
        (one_le_pow₀ (by linarith)))) (by positivity)
  · intro n _ h
    by_contra bad
    simp [vonMangoldt_apply, bad] at h

def errC := lc + 2 + excess
lemma errC0 : 0 ≤ errC := add_nonneg (add_nonneg lc0 (by norm_num)) excess_nn

theorem first_bound {x : ℝ} (hx : 1 ≤ x) : |first x - Real.log x| ≤ errC := by
  have hp := zero_lt_one.trans_le hx
  have hn : 1 ≤ ⌊x⌋₊ := Nat.floor_pos.mpr hx
  have h1 : (1:ℝ) ≤ ⌊x⌋₊ := by exact_mod_cast hn
  have hn0 := zero_lt_one.trans_le h1
  have hlog := Real.log_le_log hn0 (Nat.floor_le hp.le)
  have hdiff : Real.log x - Real.log ⌊x⌋₊ ≤ 1 := by
    rw [← Real.log_div hp.ne' hn0.ne']
    refine (Real.log_le_sub_one_of_pos (by positivity)).trans ?_
    rw [sub_le_iff_le_add,div_le_iff₀ hn0]
    linarith [Nat.lt_floor_add_one x]
  unfold errC
  rw [abs_le]
  constructor <;> linarith [(prime_diff x).1,(prime_diff x).2,
    (mang_bound hn).1,(mang_bound hn).2,excess_nn,lc0]
end DivisorMean
