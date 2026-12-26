import PairSieveStatement
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.Factorization.Basic

/-! A short Chebyshev interval carries enough logarithmic prime
weight after removing the factors of a prescribed modulus. -/
namespace PairSieve
open Finset Filter Real
open scoped Classical
noncomputable section

private lemma theta_low : ∀ᶠ x : ℝ in atTop, x/4 ≤ Chebyshev.theta x := by
  have slow := (isLittleO_log_rpow_atTop (show (0:ℝ)<1/2 by norm_num)).bound
    (show (0:ℝ)<1/32 by norm_num)
  filter_upwards [slow,eventually_ge_atTop 16] with x h big
  have one : 1 ≤ x := by linarith
  have pos : 0 < x := by linarith
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (log_nonneg one),
    abs_of_nonneg (rpow_nonneg pos.le _),← sqrt_eq_rpow] at h
  have sq := sq_sqrt pos.le
  have small : √x ≤ x := by nlinarith
  have l : log (x+2) ≤ log 2 + log x := by
    rw [← log_mul (by norm_num) pos.ne']
    exact log_le_log (by positivity) (by linarith)
  apply le_trans _ (Chebyshev.theta_ge' one)
  have a := mul_le_mul_of_nonneg_left h (sqrt_nonneg x)
  have b := mul_le_mul_of_nonneg_left log_two_gt_d9.le (show 0 ≤ x-2 by linarith)
  linarith only [a,b,l,sq,h,small,big]

private def start (t : ℝ) := (Ioc 0 ⌊t⌋₊).filter Nat.Prime

lemma raw_supply : ∀ᶠ t : ℝ in atTop, ∃ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ 2 < p) ∧
    (∀ p ∈ P, t < p ∧ (p:ℝ) ≤ 16*t) ∧ 2*t ≤ (∑ p ∈ P, log (p:ℝ)) := by
  have big : Tendsto (fun t : ℝ => 16*t) atTop atTop :=
    tendsto_id.const_mul_atTop (by norm_num)
  filter_upwards [big.eventually theta_low,eventually_ge_atTop 2] with t lo tp
  let P := start (16*t) \ start t
  have fit (p) (m : p ∈ P) : t < p ∧ (p:ℝ) ≤ 16*t := by
    obtain ⟨inc,out⟩ := mem_sdiff.mp m
    obtain ⟨mem,pr⟩ := mem_filter.mp inc
    obtain ⟨pos,up⟩ := mem_Ioc.mp mem
    exact ⟨lt_of_not_ge (fun h => out (mem_filter.mpr
      ⟨mem_Ioc.mpr ⟨pos,Nat.le_floor h⟩,pr⟩)),
      (Nat.cast_le.mpr up).trans (Nat.floor_le (by linarith))⟩
  have pr : ∀ p ∈ P, p.Prime ∧ 2 < p := by
    intro p m
    exact ⟨(mem_filter.mp (mem_sdiff.mp m).1).2,by exact_mod_cast tp.trans_lt (fit p m).1⟩
  refine ⟨P,pr,fit,?_⟩
  have inc : start t ⊆ start (16*t) := by
    intro p m
    obtain ⟨mem,h⟩ := mem_filter.mp m
    obtain ⟨pos,up⟩ := mem_Ioc.mp mem
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨pos,up.trans (Nat.floor_mono (by linarith))⟩,h⟩
  have eq : (∑ p ∈ P, log (p:ℝ)) + Chebyshev.theta t = Chebyshev.theta (16*t) := by
    exact sum_sdiff (f:=fun p : ℕ => log (p:ℝ)) inc
  have hi := Chebyshev.theta_le_log4_mul_x (by linarith : 0 ≤ t)
  have l : log 4 ≤ 2 := by
    rw [show (4:ℝ) = 2^2 by norm_num,log_pow]
    norm_num
    linarith [log_two_lt_d9]
  linarith only [lo,hi,eq,mul_le_mul_of_nonneg_right l (show 0 ≤ t by linarith)]

lemma loss {P : Finset ℕ} {n : ℕ} (pr : ∀ p ∈ P, p.Prime ∧ 2 < p) (np : 0 < n) :
    (∑ p ∈ P with p ∣ n, log (p : ℝ)) ≤ log (n:ℝ) := by
  let D := P.filter (fun p => p ∣ n)
  have sub : D ⊆ n.primeFactors := by
    intro p hp
    obtain ⟨inc,div⟩ := mem_filter.mp hp
    exact Nat.mem_primeFactors.mpr ⟨(pr p inc).1,div,np.ne'⟩
  have cost := Nat.le_of_dvd np ((prod_dvd_prod_of_subset D n.primeFactors id sub).trans
    (Nat.prod_primeFactors_dvd n))
  have pos (p : ℕ) (hp : p ∈ D) : 0 < (p:ℝ) :=
    Nat.cast_pos.mpr (pr p (mem_filter.mp hp).1).1.pos
  change (∑ p ∈ D, log (p:ℝ)) ≤ _
  rw [← log_prod (fun p hp => (pos p hp).ne')]
  exact log_le_log (prod_pos pos) (by rw [← Nat.cast_prod]; exact_mod_cast cost)

#print axioms raw_supply
#print axioms loss
end
end PairSieve
