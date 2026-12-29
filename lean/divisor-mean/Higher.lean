import MainTerm
import Mathlib.NumberTheory.Chebyshev

/-! A convergent majorant for the contribution from nontrivial prime powers. -/
open Finset Filter Topology ArithmeticFunction
open scoped ArithmeticFunction.vonMangoldt
noncomputable section
namespace DivisorMean

def logTail (n : ℕ) := Real.log n / (n:ℝ)^2

lemma logSummable : Summable logTail := by
  have h := Real.summable_one_div_nat_rpow.mpr (show (1:ℝ) < 3/2 by norm_num)
  apply Summable.of_nonneg_of_le _ _ (h.mul_left 2)
  · intro n
    by_cases hn : n = 0
    · simp [hn,logTail]
    have h1 : 1 ≤ (n:ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
    exact div_nonneg (Real.log_nonneg h1) (sq_nonneg _)
  · intro n
    by_cases hn : n = 0
    · simp [hn,logTail]
    have hp : (0:ℝ) < n := by positivity
    have hl := Real.log_le_rpow_div hp.le (show (0:ℝ)<1/2 by norm_num)
    unfold logTail
    refine (div_le_div_of_nonneg_right hl (sq_nonneg _)).trans_eq ?_
    have he : (n:ℝ)^(1/2:ℝ) * (n:ℝ)^(3/2:ℝ) = (n:ℝ)^2 := by
      rw [← Real.rpow_add hp, show (1:ℝ)/2+3/2=2 by norm_num,Real.rpow_two]
    field_simp
    nlinarith only [he]

def major (t : ℕ × ℕ) : ℝ :=
  (16 * logTail t.1) * ((t.2:ℝ)^3 * (1/2:ℝ)^t.2)

lemma logTail_nn (n : ℕ) : 0 ≤ logTail n := by
  by_cases hn : n = 0
  · simp [hn,logTail]
  have h1 : 1 ≤ (n:ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
  exact div_nonneg (Real.log_nonneg h1) (sq_nonneg _)

lemma major_nn (t : ℕ × ℕ) : 0 ≤ major t :=
  mul_nonneg (mul_nonneg (by norm_num) (logTail_nn _)) (by positivity)

lemma major_sum : Summable major :=
  (logSummable.mul_left 16).mul_of_nonneg
    (summable_pow_mul_geometric_of_norm_lt_one 3 (r := (1/2:ℝ)) (by norm_num))
    (fun i => mul_nonneg (by norm_num) (logTail_nn i)) (fun i => by dsimp; positivity)

def excess : ℝ := ∑' t, major t

lemma excess_nn : 0 ≤ excess := tsum_nonneg major_nn

def high (n : ℕ) := IsPrimePow n ∧ ¬n.Prime
lemma high_iff (n : ℕ) : high n ↔ ∃ p k : ℕ, p.Prime ∧ 2 ≤ k ∧ p^k = n := by
  constructor
  · rintro ⟨⟨p,k,hp,hk,rfl⟩,hn⟩
    have h : k ≠ 1 := fun he => hn (by simpa [he] using hp.nat_prime)
    exact ⟨p,k,hp.nat_prime, by omega,rfl⟩
  · rintro ⟨p,k,hp,hk,rfl⟩
    refine ⟨⟨p,k,Nat.prime_iff.mp hp,by omega,rfl⟩,fun h => ?_⟩
    have hd : (p^k).minFac = p := hp.pow_minFac (by omega)
    rw [h.minFac_eq] at hd
    have ht := Nat.pow_lt_pow_right hp.one_lt (show 1 < k by omega)
    rw [pow_one, hd] at ht
    exact lt_irrefl _ ht

lemma major_le {p k : ℕ} (hp : p.Prime) (hk : 2 ≤ k) :
    ((k:ℝ)+1)^2 * Real.log (↑(p^k):ℝ) / (↑(p^k):ℝ) ≤ major (p,k) := by
  have hp2 : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hk1 : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have pl := Real.log_nonneg (show 1 ≤ (p:ℝ) by linarith)
  have hp0 : (0:ℝ) < p := by linarith
  have bound : (p:ℝ)^2 * (2:ℝ)^k ≤ 4 * (p:ℝ)^k := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [pow_add,pow_add]
    nlinarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hp2 j)
      (sq_nonneg (p:ℝ))]
  have b : ((k:ℝ)+1)^2 ≤ 4 * (k:ℝ)^2 := by
    nlinarith [pow_le_pow_left₀ (by positivity : 0 ≤ (k:ℝ)+1)
      (by linarith : (k:ℝ)+1 ≤ 2*k) 2]
  simp only [Nat.cast_pow,Real.log_pow,major,logTail,div_pow,one_pow]
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_right (mul_le_mul b bound (by positivity) (by positivity)) pl]

lemma high_sum {s : Finset ℕ} {f : ℕ → ℝ} (hs : ∀ n ∈ s, high n)
    (hf : ∀ p k : ℕ, p.Prime → 2 ≤ k →
      f (p^k) ≤ ((k:ℝ)+1)^2 * Real.log (↑(p^k):ℝ) / (↑(p^k):ℝ)) :
    ∑ n ∈ s, f n ≤ excess := by
  let g := fun n : ℕ => (n.minFac, Nat.log n.minFac n)
  have hg (n) (hn : n ∈ s) : (g n).1^(g n).2 = n ∧ f n ≤ major (g n) := by
    obtain ⟨p,k,hp,hk,rfl⟩ := (high_iff n).mp (hs n hn)
    rw [show g (p^k) = (p,k) by simp [g,hp.pow_minFac (show k ≠ 0 by omega),Nat.log_pow hp.one_lt]]
    exact ⟨rfl,(hf p k hp hk).trans (major_le hp hk)⟩
  have hinj : Set.InjOn g (s : Set ℕ) := by
    intro m hm n hn he
    calc
      m = (g m).1^(g m).2 := (hg m hm).1.symm
      _ = (g n).1^(g n).2 := by rw [he]
      _ = n := (hg n hn).1
  have := major_sum.sum_le_tsum (s.image g) (fun t _ => major_nn t)
  rw [sum_image hinj] at this
  exact (sum_le_sum fun n hn => (hg n hn).2).trans this
end DivisorMean
